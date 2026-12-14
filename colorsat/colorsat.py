from random import Random, randint

import yaml
from pysat.solvers import Cadical300, Glucose4, Minicard, Gluecard4, Glucose42
from pysat.card import *
from pysat.formula import *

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
    solver = Gluecard4()

    # What type of encoding to use for cardinality constraints
    card_enc = EncType.native
    vpool = IDPool()
    
    # Construct a mapping between variables and their corresponding indices
    def get_variable_index(x, y, color_index):
        return (y * width + x) * num_colors + color_index + 1  # +1 because SAT solvers expect variables to be 1-indexed

    vpool.top = width * height * num_colors

    
    for y in range(height):
        for x in range(width):
            # Exactly one color per tile
            color_variables = [get_variable_index(x, y, color) for color in range(num_colors)]
            exactly_one_constraint = CardEnc.atmost(lits=color_variables, bound=1, vpool=vpool, encoding=EncType.pairwise)  # At most one color
            solver.append_formula(exactly_one_constraint)
            if x < width - 1 and y < height - 1:
                # No 2x2 square is monochromatic
                for color in range(num_colors):
                    square_variables = [
                        get_variable_index(x, y, color),
                        get_variable_index(x + 1, y, color),
                        get_variable_index(x, y + 1, color),
                        get_variable_index(x + 1, y + 1, color)
                    ]
                    # At most 3 of these variables must be true (to avoid monochromatic square)
                    atmost_constraint = [-var for var in square_variables]  # At most 3 true means at least 1 false
                    solver.add_clause(atmost_constraint)
    # Define connection variables for each tile and its right and bottom neighbors corresponding to whether they are the same color
    
    num_variables_before_connections = vpool.top
    num_horizontal_connections = (width - 1) * height
    def get_connection_variable_index(x, y, is_horizontal):
        if is_horizontal:
            return num_variables_before_connections + (y * (width - 1) + x) + 1  # +1 for 1-indexing
        else:
            return num_variables_before_connections + num_horizontal_connections + (y * width + x) + 1  # +1 for 1-indexing
    vpool.top += (width - 1) * height + (height - 1) * width  # Update the top of the variable pool to account for connection variables

    # Add constraints for connection variables
    for y in range(height):
        for x in range(width):
            if x < width - 1:  # Horizontal connection
                # If the connection variable is true, then the two tiles must be of the same color
                both_trues = []
                for color in range(num_colors):
                    tile1 = get_variable_index(x, y, color)
                    tile2 = get_variable_index(x + 1, y, color)
                    both_trues.append(Atom(tile1) & Atom(tile2))
                formula = Implies(Atom(get_connection_variable_index(x, y, True)), Or(*both_trues))
                formula.attach_vpool(vpool)
                solver.append_formula(formula)
            if y < height - 1:  # Vertical connection
                # If the connection variable is true, then the two tiles must be of the same color
                both_trues = []
                for color in range(num_colors):
                    tile1 = get_variable_index(x, y, color)
                    tile2 = get_variable_index(x, y + 1, color)
                    both_trues.append(Atom(tile1) & Atom(tile2))
                formula = Implies(Atom(get_connection_variable_index(x, y, False)), Or(*both_trues))
                formula.attach_vpool(vpool)
                solver.append_formula(formula)

    # Add min number of each type of tile constraint
    MIN_OF_EACH_TYPE = width * height // num_colors // 2  # At least half of the average number of tiles per color
    # Add a cardinality constraint on the number of each type of tile
    for color in range(num_colors):
        color_variables = [get_variable_index(x, y, color) for y in range(height) for x in range(width)]
        atleast_constraint = CardEnc.atleast(lits=color_variables, bound=MIN_OF_EACH_TYPE, vpool=vpool, encoding=card_enc)
        solver.append_formula(atleast_constraint)

    # Pick one random tile for each color to be the "seed" of that color's connected component
    seed_variables = []
    seed_variable_indices = []
    NUM_REACHABILITY_STEPS = width * height // 4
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
        seed_variable = get_variable_index(seed_index[0], seed_index[1], color)
        seed_variables.append(seed_variable)
        # Add a constraint that this tile must be of this color
        solver.add_clause([seed_variable])

    # Now, add a reachability constraint. Every tile must be reachable from its seed in NUM_REACHABILITY_STEPS steps.
    top_before_reachability = vpool.top
    def get_reachable_variable_index(x, y, k):
        return (y * width + x) * NUM_REACHABILITY_STEPS + k + top_before_reachability + 1
    vpool.top += width * height * NUM_REACHABILITY_STEPS

    # seeds are reachable in 0 steps, and no other tile is reachable in 0 steps
    
    for y in range(height):
        for x in range(width):
            if (x, y) in seed_variable_indices:
                solver.add_clause([get_reachable_variable_index(x, y, 0)])
            else:
                solver.add_clause([-get_reachable_variable_index(x, y, 0)])
            # Every tile must be reachable from its color's seed in NUM_REACHABILITY_STEPS steps
            solver.add_clause([get_reachable_variable_index(x, y, NUM_REACHABILITY_STEPS - 1)])


    # For larger k, a tile is reachable in k steps if it or any of its neighbors of the same color are reachable in k-1 steps
    for k in range(1, NUM_REACHABILITY_STEPS):
        for y in range(height):
            for x in range(width):
                # Encode (reachable at step k) => (some neighbor of the same color is reachable or self reachable at k-1)
                neighbors = []
                if x > 0:
                    neighbors.append((get_reachable_variable_index(x - 1, y, k-1), get_connection_variable_index(x - 1, y, True)))
                if x < width - 1:
                    neighbors.append((get_reachable_variable_index(x + 1, y, k-1), get_connection_variable_index(x, y, True)))
                if y > 0:
                    neighbors.append((get_reachable_variable_index(x, y - 1, k-1), get_connection_variable_index(x, y - 1, False)))
                if y < height - 1:
                    neighbors.append((get_reachable_variable_index(x, y + 1, k-1), get_connection_variable_index(x, y, False)))

                # Create a clause for the reachability constraint.
                # It should look like current <=> ((neighbor1 and connection1) or (neighbor2 and connection2) or ...)
                current = get_reachable_variable_index(x, y, k)
                current_before = get_reachable_variable_index(x, y, k-1)
                # Create a list of all the neighbor and connection pairs
                right_side_ands = [Atom(neighbor) & Atom(connection) for neighbor, connection in neighbors]
                if right_side_ands:
                    # some neighbor or self reachable at k-1
                    right_side_or = Or(Atom(current_before), *right_side_ands)
                    # With the implies before it
                    full_formula = Implies(Atom(current), right_side_or)
                    full_formula.attach_vpool(vpool)
                    solver.append_formula(full_formula)
    
    # Check if the problem is satisfiable
    if solver.solve():
        print("The problem is satisfiable.")
    else:
        print("The problem is not satisfiable.")
        return None
    model = solver.get_model()
    assert model is not None, "Model should not be None if the problem is satisfiable"

    true_variables = set(var for var in model if var > 0)

    # Return the tile indices placed in each location
    result = []
    for y in range(height):
        row = []
        for x in range(width):
            for color_index in range(num_colors):
                if get_variable_index(x, y, color_index) in true_variables:
                    row.append(color_index)
                    break
            else:
                print(f"Error No tile found for position ({x}, {y})")
                return None
        result.append(row)

    return result


# tiles = get_all_tiles()
TILE_SIZE = 16
colors = [Color(255, 0, 0),
        Color(0, 255, 0), 
        Color(0, 0, 255)] 
result = solve(11,11, len(colors))
if result is not None:
    draw_map(colors, TILE_SIZE, result)

