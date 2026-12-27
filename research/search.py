import urllib.request as u, urllib.parse as p, json,time,csv
out=open('search.tsv','w')
w=csv.writer(out,delimiter='\t')
w.writerow(['index','query','count','partial','result','title'])
for kind,qs in [
 ('repositories',['"optimal pebbling" in:readme','"staircase" pebbling in:readme','pebbling language:Lean','"graph pebbling" in:readme']),
 ('commits',['"optimal pebbling"','"staircase pebbling"','"pebbling" "periodicity"','"pebbling" "finite automaton"']),
 ('issues',['"optimal pebbling"','"staircase" "pebbling"']),
 ('code',['"optimal pebbling" "periodic"','"optimal pebbling" "staircase"','"pebbling" language:Lean','"pebbling" "semilinear"']),
 ('openalex',['"optimal pebbling"','"staircase graphs" AND pebbling','"optimal pebbling" AND "periodic"','"optimal pebbling" AND "strips"','"optimal pebbling" AND "automata"','"optimal pebbling" AND "bounded" AND "distribution"']),
 ('citations',['10.1016/j.disc.2018.06.042'])]:
 for q in qs:
  try:
   url='https://api.github.com/search/'+kind+'?per_page=100&q='+p.quote(q)
   if kind=='openalex':url='https://api.openalex.org/works?per_page=200&select=title,doi,id&search='+p.quote(q)
   if kind=='citations':
    id=json.load(u.urlopen('https://api.openalex.org/works/doi:'+q))['id'].split('/')[-1]
    url='https://api.openalex.org/works?filter=cites:'+id
   j=json.load(u.urlopen(u.Request(url,headers={'User-Agent':'StaircaseResearch'}),timeout=20))
   count=j.get('total_count',j.get('meta',{}).get('count'))
   for a in j.get('items',j.get('results',[])) or [{}]:
    w.writerow([kind,q,count,j.get('incomplete_results',''),a.get('html_url') or a.get('doi') or a.get('id'),(a.get('title') or a.get('commit',{}).get('message') or a.get('description') or '')[:180].replace('\n',' ')])
   print(kind,q,count,flush=True)
  except Exception as e:w.writerow([kind,q,str(e)]);print(kind,q,e,flush=True)
  out.flush();time.sleep(1)
