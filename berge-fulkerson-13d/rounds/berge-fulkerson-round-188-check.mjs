// Exact integer checker for the remaining twelve-dimensional case.
// Run with Node.js 22+ as: node berge-fulkerson-round-188-check.mjs
// Graph vertices use small integer bitsets. Cut-family masks use BigInt.
// The accompanying round note proves why every candidate appears in this search.


const pairs=[];for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)pairs.push((1<<i)|(1<<j));
const pCore=[];for(let i=0;i<10;i++)for(let j=i+1;j<10;j++)if(!(pairs[i]&pairs[j]))pCore.push([i,j]);
function perms(a){return a.length?a.flatMap((x,i)=>perms(a.filter((_,j)=>j!==i)).map(p=>[x,...p])):[[]];}
const pAutos=perms([0,1,2,3,4]).map(p=>pairs.map(x=>pairs.indexOf(p.reduce((s,j,i)=>s+((x>>i&1)<<j),0))));
function coreData(a){
  if(!a)return [pCore,10,pAutos];
  const neigh=pCore.filter(e=>e.includes(0)).map(e=>e[1]);
  const ns=[0,10,11],core=pCore.filter(e=>!e.includes(0));
  for(let i=0;i<3;i++){core.push([ns[i],neigh[i]].sort((a,b)=>a-b));core.push([ns[i],ns[(i+1)%3]].sort((a,b)=>a-b));}
  const autos=pAutos.filter(p=>p[0]===0).map(p=>{let z=p.slice();ns.forEach((u,i)=>z[u]=ns[neigh.indexOf(p[neigh[i]])]);return z;});
  return [core,12,autos];
}
const bit=x=>1<<x;
const low=x=>31-Math.clz32(x&-x);
function pop(x){let k=0;while(x){x&=x-1;k++;}return k;}
function prepare(a,t,records) {
  const [core,n0]=coreData(a),h=[],wh=[],adj=[],cuts=[];
  const ds=Array(core.length).fill(0);for(const [e,k] of records)ds[e]=k;
  let n=n0;
  const paths=core.map(([u,v],i)=>[u,...Array.from({length:2*ds[i]},()=>n++),v]);
  const byPath=paths.map((row)=>row.flatMap((u,j)=>{if(j+1===row.length)return [];h.push([u,row[j+1]]);wh.push(j%2?2:1);return h.length-1;}));
  const oldN=n, triple=[];
  for(let i=0;i<t;i++){triple.push(bit(n)|bit(n+1));h.push([n,n+1]);wh.push(3);n+=2;}
  for(let i=0;i<n;i++)adj.push(0);
  h.forEach(([u,v])=>{adj[u]|=bit(v);adj[v]|=bit(u);});
  const full=bit(n)-1;
  function add(shore,tags,ids,tri){
    for(let tMask=0;tMask<bit(t);tMask++){
      let s=shore;
      for(let j=0;j<t;j++)if(tMask&bit(j))s|=triple[j];
      if(pop(s)>=5&&pop(full^s)>=5){
        if(!tags.length||ids.length<2)throw Error("No required light label");
        cuts.push({s,tags,ids,tri});
      }
    }
  }
  const base=Array.from({length:n0},(_,v)=>bit(v));
  if(a)base.push(bit(0)|bit(10)|bit(11));
  base.forEach((mask,bi)=>{
    const isTriangle=bi>=n0;
    const es=core.map(([u,v],i)=>Boolean(bit(u)&mask)!==Boolean(bit(v)&mask)?i:-1).filter(x=>x>=0);
    function scan(k,s,tags,ids){
      if(k===es.length){if(tags.length)add(s,tags,ids,isTriangle);return;}
      const e=es[k],direct=Boolean(mask&bit(paths[e][0])),p=direct?paths[e]:paths[e].toReversed();
      for(let j=0;j<=ds[e];j++){
        let ss=s;for(let l=1;l<=2*j;l++)ss|=bit(p[l]);
        const id=byPath[e][2*(direct?j:ds[e]-j)];
        scan(k+1,ss,isTriangle||j?[...tags,id]:tags,[...ids,id]);
      }
    }
    scan(0,mask,[],[]);
  });
  for(let e=0;e<paths.length;e++)for(let x=1;x<=2*ds[e];x++)for(let y=x;y<=2*ds[e];y+=2){
    let s=0;for(let i=x;i<=y;i++)s|=bit(paths[e][i]);
    const l=byPath[e][x-1],r=byPath[e][y];
    add(s,[wh[l]===1?l:r],[l,r],false);
  }
  const packs=new Map(), sep=cuts.map(c=>cuts.map(q=>{const d=pop(c.s^q.s);return Math.min(d,n-d)>=4;}));
  function pack(k,C,T,mask){
    if(C.length===5){
      const key=C.join(',');
      if(!packs.has(key))packs.set(key,{C,T:[]});
      packs.get(key).T.push(T);return;
    }
    for(let j=k;j<cuts.length;j++)if(C.every(i=>sep[i][j]))for(const e of cuts[j].tags)if(!T.includes(e)){
      const cc=[...C,j],tt=[...T,e];
      if(cc.some((i,k)=>cuts[i].ids.length===3&&cuts[i].ids.filter(e=>tt.includes(e)&&e!==tt[k]).length>=2))continue;
      pack(j+1,cc,tt,0);
    }
  }pack(0,[],[],0);
  // Drop unused cuts and renumber to keep the fast bitset implementation.
  const used=new Set([...packs.values()].flatMap(x=>x.C)),rename=new Map([...used].map((x,i)=>[x,i]));
  return {n,n0,oldN,h,wh,adj,cuts:[...used].map(i=>cuts[i]),packs:[...packs.values()].map(p=>({...p,C:p.C.map(i=>rename.get(i))}))};
}
function allShapes(a,t,d){
  const [core,n0,autos]=coreData(a);
  const eMap=new Map(core.map(([u,v],i)=>[u*16+v,i]));
  const maps=autos.map(p=>core.map(([u,v])=>eMap.get(Math.min(p[u],p[v])*16+Math.max(p[u],p[v]))));
  const out=[],buf=Array(core.length).fill(0);
  function rec(i,left){
    if(!left){
      if(maps.some(m=>{for(let j=0;j<m.length;j++){let q=buf[m[j]]-buf[j];if(q)return q<0;}return false;}))return;
      out.push(buf.map((x,i)=>x?[i,x]:null).filter(Boolean));return;
    }
    if(i===buf.length)return;
    for(let j=0;j<=left;j++){buf[i]=j;rec(i+1,left-j);buf[i]=0;}
  }rec(0,d);
  return out;
}
function cutsExceedBitCapacity(cuts) { return cuts.length > 60; }

function searchTemplate(a,t,prep){
 const {n,n0,oldN,h:mH,wh:wH,adj:hAdj,cuts:preCuts,packs:prePacks}=prep;
 const full=(1<<n)-1, bit=x=>1<<x, count=pop;
 const cutBit=x=>1n<<BigInt(x);
 const cutLow=(x)=>{const z=Number(x & 0xffffffffn);return z?31-Math.clz32(z&-z):63-Math.clz32(Number(x>>32n)&-Number(x>>32n));};
 if(cutsExceedBitCapacity(preCuts))throw new Error('Unexpected cut-mask size');
 const cuts=preCuts.map(c=>({...c,mask:c.s}));
 const packsByMask=new Map(prePacks.map(p=>[p.C.reduce((m,q)=>m|cutBit(q),0n),p.T.map(row=>row.map((q,j)=>[p.C[j],q]))]));
 const fullPacks=[...packsByMask.keys()];
  let extraCount=0,passCount=0,weighted=0,potential=0,strict=0;
  const examples=[];
  const vMasks=Array(n).fill(0n);
  cuts.forEach((c,i)=>{for(let v=0;v<n;v++)if(c.mask&bit(v))vMasks[v]|=cutBit(i);});
  const zList=[],zCross=Array(cuts.length).fill(0),zAdj=Array(n).fill(0); const cache=new Map(); let between=0,outside=0;
  const lowest=(mask)=>31-Math.clz32(mask&-mask);
  const demand=Array(n).fill(0);
  const crossingCuts = Array.from({length:n}, (_,u) =>
    Array.from({length:n}, (_,v) => cuts.flatMap((cut,j) =>
      Boolean(cut.mask & bit(u)) !== Boolean(cut.mask & bit(v)) ? [j] : [])));
  const lowCutNumbers = cuts.map((_,j)=>j<30?2**j:0);
  const highCutNumbers = cuts.map((_,j)=>j>=30?2**(j-30):0);
  function maxCross(edges,cap=5){
    if(edges.length<cap)return false;
    function rec(i,u,k){
      if(!k)return true;
      if(edges.length-i<k)return false;
      for(let j=i;j<=edges.length-k;j++){
        if((u&edges[j])===0&&rec(j+1,u|edges[j],k-1))return true;
      }return false;
    }
    return rec(0,0,cap);
  }
  function perfectMatchingRows(E){
    const edgeAt=Array.from({length:n},()=>[]);
    E.forEach(([u,v],e)=>{edgeAt[u].push([v,e]);edgeAt[v].push([u,e]);});
    let rows=[];
    function rec(vs,ids){
      if(!vs){rows.push(ids);return;}
      const u=lowest(vs),other=vs^bit(u);
      for(const [v,e] of edgeAt[u])if(other&bit(v))rec(other^bit(v),[...ids,e]);
    }
    rec(full,[]);
    return rows;
  }
  function hostCheck(usablePacks,w,edges,cap){
    const support=edges.concat([]);
    const rows=perfectMatchingRows(support);
    const rCuts=rows.map(r=>r.reduce((acc,e)=>{const [u,v]=edges[e];let m=vMasks[u]^vMasks[v];while(m){const c=cutLow(m);acc[c]++;m&=m-1n;}return acc;},Array(cuts.length).fill(0)));
    for(const pack of usablePacks){
      let choices=[];
      for(let z=pack;z;z&=z-1n){
        const c=cutLow(z),chosen=[];
        for(let r=0;r<rows.length;r++){
          if(rCuts[r][c]!==5)continue;
          let valid=true;
          for(let u=pack^cutBit(c);u;u&=u-1n)if(rCuts[r][cutLow(u)]!==1){valid=false;break;}
          if(valid&&rows[r].every(e=>cap[e]>0))chosen.push(r);
        }
        if(!chosen.length){choices=[];break;}choices.push(chosen);
      }
      if(!choices.length)continue;
      const acc=cap.slice(),chosen=[];
      function fit(i){
        if(i===5)return true;
        for(let r of choices[i])if(rows[r].every(e=>acc[e]>0)){
          for(let e of rows[r])acc[e]--;
          chosen.push(r);
          if(fit(i+1))return true;
          chosen.pop();for(let e of rows[r])acc[e]++;
        }return false;
      }
      if(!fit(0))continue;
      potential++;
      const weightAdj=Array.from({length:n},()=>[]);
      for(let [e,[u,v]] of edges.entries()){weightAdj[u].push([v,w[e]]);weightAdj[v].push([u,w[e]]);}
      let ok=true;
      const wide=new Int16Array(1<<(n-1));
      let side=(1<<(n-1))-1;
      // Each unoriented cut is represented by the shore omitting the last vertex.
      for(let s=1;s<=side;s++){
        const u=lowest(s),prior=s^bit(u);
        let c=wide[prior]+4;
        for(const [v,weight] of weightAdj[u])if(prior&bit(v))c-=2*weight;
        wide[s]=c;
        if(c<6){let k=count(s),sm=Math.min(k,n-k);if((k%2&&sm>=3)||(!(k%2)&&sm>=4)){ok=false;break;}}
      }
      if(ok){
        strict++;
        if(examples.length<5)examples.push({edges,w,rows:chosen.map(i=>rows[i]),pack:pack.toString()});
      }
      return;
    }
  }
  function consider(high){
    extraCount++;
    let lowMask=0, highMask=0;
    for(let j=0;j<cuts.length;j++){
      const width=cuts[j].ids.length+zCross[j];
      if(width>=5&&width<=6){
        lowMask+=lowCutNumbers[j];
        highMask+=highCutNumbers[j];
      }
    }
    let valid=BigInt(lowMask) | (BigInt(highMask)<<30n);
    let p0=cache.get(valid); if(p0===undefined){ p0=fullPacks.filter(o=>(o&valid)===o);cache.set(valid,p0); } if(!p0.length)return;
    for(let q=valid;q;q&=q-1n){
      let i=cutLow(q), c=cuts[i];
      const e=c.ids.map(j=>bit(mH[j][0])|bit(mH[j][1]));
      for(const [u,v] of zList)if((vMasks[u]^vMasks[v])&cutBit(i))e.push(bit(u)|bit(v));
      if(!maxCross(e))valid^=cutBit(i);
    }
    const packs=p0.filter(o=>(o&valid)===o);
    if(!packs.length)return;
    passCount++;
    const hOpp=Array.from({length:n},()=>[]),edges=mH.concat(zList);
    for(let [i,[u,v]] of edges.entries())if(!(high&(bit(u)|bit(v)))){hOpp[u].push([v,i]);hOpp[v].push([u,i]);}
    let matching=Array.from({length:t},(_,j)=>mH.length-t+j);
    function heavy(vs){
      if(vs){
        const u=lowest(vs),other=vs^bit(u);
        for(const [v,j] of hOpp[u])if(other&bit(v)){matching.push(j);heavy(other^bit(v));matching.pop();}
        return;
      }
      let ws=Array(edges.length).fill(1);
      for(const j of matching)ws[j]=2;
      if(wH.every((w,j)=>w<=ws[j]))return;
      if(a===1&&t===0&&matching.filter(j=>j>=mH.length).length>1)return;
      if(t===2&&a===1&&matching.some(j=>j>=mH.length))return;
      let weightOk=0n;
      for(let i=0;i<cuts.length;i++)if(valid&cutBit(i)){
        const c=cuts[i];
        let ww=c.ids.length+zCross[i];
        for(let j of matching){
          const [u,v]=edges[j];
          if((vMasks[u]^vMasks[v])&cutBit(i))ww++;
        }
        if(ww===6)weightOk|=cutBit(i);
      }
      const good=packs.filter(pack=>(pack&weightOk)===pack&&packsByMask.get(pack).some(p=>p.every(([,j])=>ws[j]===1)));
      if(!good.length)return;
      weighted++;
      const cap=ws.map((w,j)=>2*w-(wH[j]??0));
      hostCheck(good,ws,edges,cap);
    }
    heavy(((1<<oldN)-1)^high);
  }

  function highs(high,k,start){
    if(k){for(let j=start;j<=oldN-k;j++)highs(high|bit(j),k-1,j+1);return;}
    for(let i=0;i<n;i++) demand[i]=(i>=oldN?2:(i>=n0?1:0))+((high&bit(i))?1:0);
    function addExtra(unused,last){
      if(!unused){consider(high);return;}
      const s=lowest(unused),us=unused&~bit(s)&~hAdj[s],other=us&~zAdj[s];
      for(let q=other;q;q&=q-1){
        const u=lowest(q);
        if(u<=last)continue;
        const bridge= t===2 && s>=oldN && u>=oldN && ((s-oldN)>>1)!==((u-oldN)>>1);
        const external=t===2 && s<oldN && u<oldN;
        if(bridge&&between>=1)continue;
        if(external&&outside>=1-a)continue;
        if(bridge)between++;
        if(external)outside++;
        const boundary=crossingCuts[s][u];
        for(const j of boundary)zCross[j]++;
        zAdj[s]|=bit(u);zAdj[u]|=bit(s);
        demand[s]--;demand[u]--;zList.push([s,u]);
        addExtra(unused&~(demand[s]?0:bit(s))&~(demand[u]?0:bit(u)),demand[s]?u:-1);
        zList.pop();demand[s]++;demand[u]++;
        zAdj[s]^=bit(u);zAdj[u]^=bit(s);
        for(const j of boundary)zCross[j]--;
        if(bridge)between--;
        if(external)outside--;
      }
    }
    addExtra(demand.reduce((s,k,i)=>s|(k?bit(i):0),0),-1);
  }highs(0,22-n,0);
  return {a,t,n,cuts:cuts.length,packs:fullPacks.length,extraCount,passCount,weighted,potential,strict,examples};
}

function* runChecker() {
  for (let a = 0; a <= 1; a++) {
    for (let t = 0; t <= 2; t++) {
      for (let d = 1; a + t + d <= 5; d++) {
        const totals = {
          a, t, d, templates: 0, packed: 0,
          extraCount: 0, passCount: 0, weighted: 0, potential: 0, strict: 0,
        };
        const examples = [];
        for (const template of allShapes(a, t, d)) {
          totals.templates++;
          const prep = prepare(a, t, template);
          if (!prep.packs.length) continue;
          totals.packed++;
          const result = searchTemplate(a, t, prep);
          for (const field of ["extraCount", "passCount", "weighted", "potential", "strict"]) {
            totals[field] += result[field];
          }
          if (result.examples.length) examples.push({template, ...result});
        }
        yield {totals, examples};
      }
    }
  }
}

let parameterGroups = 0;
let templates = 0;
for (const {totals, examples} of runChecker()) {
  parameterGroups++;
  templates += totals.templates;
  console.log(JSON.stringify(totals));
  if (totals.potential !== 0) {
    if (examples.length) console.log(JSON.stringify(examples));
    throw new Error("A candidate survived the five-matching check before the final odd-cut filter");
  }
}
if (parameterGroups !== 21 || templates !== 1198) {
  throw new Error(`Incomplete enumeration: ${parameterGroups} parameter groups, ${templates} templates`);
}
