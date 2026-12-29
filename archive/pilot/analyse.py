import statistics, math, sys
for fn in sys.argv[1:]:
 r=[l.split() for l in open(fn)]
 times=[float(row[5]) for row in r]
 print(fn,len(r),"median", round(statistics.median(times),3),"minmax",min(times),max(times))
 for k,bits in enumerate([15,16,20,25]):
  M=2**bits
  counts=[int(l[7+k].split('/')[1]) for l in r]
  estimate=sum(M*(1-1/M)**(int(row[3])-(int(row[11]) if len(row)>11 else 0)) for row in r)
  print(bits,'actual hits',sum(counts),'missing',M*len(r)-sum(counts),'pred missing',round(estimate,3), '% reached',round(sum(counts)/len(r)/M*100,6))
