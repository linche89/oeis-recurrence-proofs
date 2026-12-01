#!/bin/bash
source ~/anaconda3/etc/profile.d/conda.sh
conda create -y -n sage -c conda-forge --override-channels sage python=3.11 numpy python-flint > /tmp/sage_install.log 2>&1
echo "EXIT=$?" >> /tmp/sage_install.log
tail -3 /tmp/sage_install.log
