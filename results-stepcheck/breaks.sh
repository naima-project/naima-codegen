#!/bin/bash
# the two planted breaks on scratch copies of disk (sync folder name kept, so the module name is the same)
export PATH=~/mcrl2/root/usr/bin:~/.cargo/bin:$PATH LD_LIBRARY_PATH=~/mcrl2/root/usr/lib PYTHONPATH=~/stepcheck/new/small
D=~/stepcheck/models/sync/disk
for b in 1 2; do rm -rf ~/stepcheck/break$b; mkdir -p ~/stepcheck/break$b/sync; cp -r $D ~/stepcheck/break$b/sync/; done
# (i) one output changed: changed_i says flush instead of where
sed -i 's/out_store(s, changed_i) = \[if(seen(s) == zero_num, where_o,/out_store(s, changed_i) = [if(seen(s) == zero_num, flush_o,/' ~/stepcheck/break1/sync/disk/spec.mcrl2
# (ii) two outputs swapped: reading_i says read_hub before where
sed -i 's/\[where_o, read_hub_o(h)\]/[read_hub_o(h), where_o]/' ~/stepcheck/break2/sync/disk/spec.mcrl2
for b in 1 2; do echo "== break$b"; diff $D/spec.mcrl2 ~/stepcheck/break$b/sync/disk/spec.mcrl2; python3 ~/stepcheck/plant.py $D ~/stepcheck/break$b/sync/disk; echo "exit=$?"; done
echo "== control: plant.py with no break"; python3 ~/stepcheck/plant.py $D $D; echo "exit=$?"
