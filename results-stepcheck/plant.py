"""plant.py <original folder> <broken folder>: check_small.py with the generated code (and its walk) from the original
model and the model from the broken copy, so a break planted in the model alone must give BAD."""
import sys, os, runpy, small
orig = os.path.abspath(sys.argv.pop(1)); m0, w0 = small.main, small.walk
small.main = lambda d, out: m0(orig, out); small.walk = lambda d, *a: w0(orig, *a)
runpy.run_path(os.path.join(os.path.dirname(small.__file__), 'check_small.py'), run_name='__main__')
