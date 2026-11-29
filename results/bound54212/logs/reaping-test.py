import subprocess,sys
child = subprocess.run([sys.executable, "-c", "import time; b=bytearray(64*1024*1024); time.sleep(20)"])
raise SystemExit(0 if child.returncode == -15 else 1)
