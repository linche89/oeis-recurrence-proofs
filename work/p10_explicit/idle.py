"""Run a python script at idle CPU priority: python idle.py script.py args..."""
import sys, runpy, psutil
psutil.Process().nice(psutil.IDLE_PRIORITY_CLASS)
sys.argv = sys.argv[1:]
runpy.run_path(sys.argv[0], run_name='__main__')
