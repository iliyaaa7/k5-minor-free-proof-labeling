"""Independent finite checks; Python is NOT Lean kernel verification."""
import itertools
import networkx as nx

V = range(8)
G = nx.Graph()
G.add_nodes_from(V)
G.add_edges_from((i,(i+1)%8) for i in V)
G.add_edges_from((i,i+4) for i in range(4))

def rotate(x,p): return [(x+z)%8 for z in p]
def routes(x,y):
    if (x+4)%8 == y:
        return rotate(x,[0,1,2,3,4]), rotate(x,[0,7,6,5,4])
    if (x+1)%8 == y:
        return rotate(x,[0,7,6,5,1]), rotate(x,[0,4,3,2,1])
    return rotate(y,[0,7,6,5,1])[::-1], rotate(y,[0,4,3,2,1])[::-1]

count=0
for x,y in itertools.product(V, repeat=2):
    if not G.has_edge(x,y): continue
    p,q=routes(x,y)
    for r in (p,q):
        assert r[0]==x and r[-1]==y and len(set(r))==len(r)
        assert all(G.has_edge(a,b) and {a,b}!={x,y} for a,b in zip(r,r[1:]))
    assert not set(p[1:-1]) & set(q[1:-1])
    count+=1
print('V8 route check: PASS, ordered edges:',count)

stats={'planar':0,'V8':0,'V8-chord':0}
for mask in range(256):
    nodes=[i for i in V if mask>>i&1]
    edges=list(G.subgraph(nodes).edges())
    for em in range(1<<len(edges)):
        H=nx.Graph(); H.add_nodes_from(nodes)
        H.add_edges_from(e for k,e in enumerate(edges) if em>>k&1)
        if nx.check_planarity(H)[0]: stats['planar']+=1
        elif len(nodes)==8 and H.number_of_edges()==12: stats['V8']+=1
        else:
            assert len(nodes)==8 and H.number_of_edges()==11
            missing=set(map(frozenset,G.edges()))-set(map(frozenset,H.edges()))
            (e,)=missing; a,b=e
            assert (a-b)%8==4
            stats['V8-chord']+=1
print('V8 subgraph classification: PASS',stats,'total',sum(stats.values()))

count=0
for p,c in itertools.product(('P','V'),repeat=2):
    for link in (False,True):
        if link and p==c=='P': continue
        for q in range(1+(3 if p=='P' else 4)):
            top=0 if not link else q+1 if p=='P' else 1+(q+1)//2
            for qc in range(top+1):
                assert qc <= (3 if c=='P' else 4)
                assert qc+1<=5
                count+=1
print('Congestion arithmetic: PASS, admissible transitions:',count)
