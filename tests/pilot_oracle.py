"""decode the original 25-bit file format as an independent reference."""
from array import array

MISSING = 0xffffffff

def unpack(key):
    # the pilot emits x=31..33 for each row followed by x=30 for each row.
    shape = 0
    for row in range(4):
        left = (key >> (3 - row)) & 1
        right = (key >> (13 - 3 * row)) & 7
        shape = (shape << 4) | (left << 3) | right
    return shape


UNPACK = [unpack(key) for key in range(65536)]


def index_outputs(records):
    """first edit per image, then number of edits. bit 15 is the top left."""
    first = array('I', [MISSING]) * 65536
    counts = array('I', [0]) * 65536
    for edit, word in enumerate(records):
        shape = UNPACK[((word >> 13) << 4) | ((word >> 6) & 15)]
        if counts[shape] == 0:
            first[shape] = edit
        counts[shape] += 1
    return first, counts
