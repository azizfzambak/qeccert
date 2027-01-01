import sys
for m in('d5X','d5Z'):
    for tag in('10','5'):
        q=open(f'/root/w/g/R.{m}.hi{tag}').read().split('\n');n=240
        for c in(24,60,96,120,144,180,216):
            q[1]=' '.join(map(str,sorted(range(n),key=lambda i:(abs(i-c),i))));open(f'C{c}.{m}.hi{tag}','w').write('\n'.join(q))
