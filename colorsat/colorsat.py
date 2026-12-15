from functools import lru_cache
from random import Random, randint
from time import time

from pysmt.shortcuts import *
from pysmt.typing import *

# Color is just 3 ints
class Color:
    def __init__(self, r: int, g: int, b: int):
        self.rgb = (r, g, b)

# Turn a list of tiles into an image
def draw_map(color_list: list[Color], tile_size: int, color_indices: list[list[int]]):
    from PIL import Image
    map_width = len(color_indices[0]) * tile_size
    map_height = len(color_indices) * tile_size
    map_image = Image.new("RGB", (map_width, map_height))

    for y, row in enumerate(color_indices):
        for x, color_index in enumerate(row):
            color = color_list[color_index]
            for dy in range(tile_size):
                for dx in range(tile_size):
                    map_image.putpixel((x * tile_size + dx, y * tile_size + dy), color.rgb)

    map_image.show()
    input("Press Enter to save the image as output.png...")
    map_image.save("output.png")


def solve(width: int, height: int, num_colors: int):
    """
    Fill grid with colors such that all tiles of one color are connected and no monochromatic 2x2 squares
    """
    
    # Construct a solver instance for smt
    with Solver(name="z3") as solver:

        # cached
        @lru_cache(maxsize=None)
        def get_tile_symbol(x,y):
            return Symbol(f"tile_{x}_{y}", INT)

        for y in range(height):            
            for x in range(width):
                # Tile is a number between 0 and num_colors-1, representing the color of the tile at (x, y)
                tile= get_tile_symbol(x,y)
                # Add a constraint that the tile must be between 0 and num_colors-1
                domain = (Int(0) <= tile) & (tile < Int(num_colors))
                solver.add_assertion(domain)

                # Add a constraint that no 2x2 square can be monochromatic
                if x > 0 and y > 0:
                    top_left = get_tile_symbol(x-1,y-1)
                    top_right = get_tile_symbol(x,y-1)
                    bottom_left = get_tile_symbol(x-1,y)
                    bottom_right = get_tile_symbol(x,y)
                    # Add a constraint that not all four tiles are the same color
                    no_monochromatic_square = Not(And(Equals(top_left, bottom_right), Equals(top_right, bottom_left), Equals(top_left, top_right)))
                    solver.add_assertion(no_monochromatic_square)

        
            
        # # Add min number of each type of tile constraint
        # MIN_OF_EACH_TYPE = width * height // num_colors // 2  # At least half of the average number of tiles per color
        # # Add a cardinality constraint on the number of each type of tile
        # for color in range(num_colors):
        #     color_variables = [get_variable_index(x, y, color) for y in range(height) for x in range(width)]
        #     atleast_constraint = CardEnc.atleast(lits=color_variables, bound=MIN_OF_EACH_TYPE, vpool=vpool, encoding=card_enc)
        #     solver.append_formula(atleast_constraint)

        # Pick one random tile for each color to be the "seed" of that color's connected component
        seed_variable_indices = []
        NUM_REACHABILITY_STEPS = width * height
        for color in range(num_colors):
            # Pick a random tile for this color
            seed_index = (-1, -1)
            while True:
                x = randint(0, width - 1)
                y = randint(0, height - 1)
                if (x, y) not in seed_variable_indices:
                    seed_index = (x, y)
                    break
            seed_variable_indices.append(seed_index)
            seed_variable = get_tile_symbol(seed_index[0], seed_index[1])
            # Add a constraint that this tile must be of this color
            solver.add_assertion(Equals(seed_variable, Int(color)))
        
        # Encode reachability by giving each tile a rank, corresponding to the number of steps it takes to reach it from its color's seed tile
        @lru_cache(maxsize=None)
        def get_variable_rank(x, y):
            return Symbol(f"rank_{x}_{y}", INT)
        
        # Each rank variable must be between 0 and NUM_REACHABILITY_STEPS-
        for y in range(height):
            for x in range(width):
                rank_variable = get_variable_rank(x, y)
                if (x, y) in seed_variable_indices:
                    # If this tile is a seed, its rank must be 0
                    solver.add_assertion(Equals(rank_variable, Int(0)))
                else:
                    # Must be reachable in this number of steps
                    # solver.add_assertion(rank_variable < Int(NUM_REACHABILITY_STEPS))
                    solver.add_assertion(rank_variable > Int(0))

                    # Must have a neighbor of the same color with a rank one less than this tile's rank
                    neighbors = []
                    if x > 0:
                        neighbors.append((x - 1, y))
                    if x < width - 1:
                        neighbors.append((x + 1, y))
                    if y > 0:
                        neighbors.append((x, y - 1))
                    if y < height - 1:
                        neighbors.append((x, y + 1))

                    solver.add_assertion(Or(
                        LT(get_variable_rank(*neighbor), rank_variable) & Equals(get_tile_symbol(x, y), get_tile_symbol(*neighbor)) 
                        for neighbor in neighbors
                    ))
        
        if solver.solve():
            print("The problem is satisfiable.")
        else:
            print("The problem is not satisfiable.")
            return None

        # Return the tile indices placed in each location
        result = []
        for y in range(height):
            row = []
            for x in range(width):
                tile = get_tile_symbol(x,y)
                color_index = solver.get_value(tile).constant_value()
                row.append(color_index)
                
            result.append(row)

        return result


# tiles = get_all_tiles()
TILE_SIZE = 16

colors = [
    Color(250, 70, 70), # red
    Color(80, 234, 134),  # green
    Color(41, 123, 247),  # blue
]

# Start a timer
timer_start = time()
result = solve(20,20, len(colors))
timer_end = time()
print(f"Time taken: {timer_end - timer_start:.2f} seconds")

if result is not None:
    draw_map(colors, TILE_SIZE, result)
