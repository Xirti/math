const N=7, FULL=127;
const pop=Array.from({length:128},(_,x)=>{let n=0;while(x){x&=x-1;n++;}return n;});
const pairRows=Array.from({length:128},(_,i)=>i).filter(i=>pop[i]===2);
const heavyRows=Array.from({length:128},(_,i)=>i).filter(i=>pop[i]===4);
const pmaps=[];
function genPerm(a,k=0){
  if(k===N){ const f=new Uint8Array(128); for(let m=1;m<=FULL;m++){const t=m&-m; f[m]=f[m^t]|(1<<a[31-Math.clz32(t)]);}pmaps.push(f);return; }
  for(let i=k;i<N;i++){[a[k],a[i]]=[a[i],a[k]];genPerm(a,k+1);[a[k],a[i]]=[a[i],a[k]];}
}
genPerm(Array.from({length:N},(_,i)=>i));
const pairToMask=new Int32Array(128); pairRows.forEach((s,i)=>pairToMask[s]=1<<i);
function combinations(a,k,visit){
  const chosen=[];
  function go(start){if(chosen.length===k)return visit(chosen);for(let j=start;j<=a.length-k+chosen.length;j++){chosen.push(a[j]);go(j+1);chosen.pop();}}
  go(0);
}
function unitTemplates(k){
  const seen=new Set(), templates=[];
  combinations(pairRows,k,rows=>{
    const mask=rows.reduce((m,r)=>m|pairToMask[r],0); if(seen.has(mask))return;
    const stabilizer=[];
    for(const f of pmaps){const x=rows.reduce((m,r)=>m|pairToMask[f[r]],0);seen.add(x);if(x===mask)stabilizer.push(f);}
    templates.push({rows:[...rows],stabilizer});
  });return templates;
}
function rank2(arr){
  const piv=new Uint8Array(7);let rank=0;
  for(let x of arr)while(x){const i=31-Math.clz32(x);if(piv[i])x^=piv[i];else{piv[i]=x;rank++;break;}}
  return rank;
}
function detBareiss(rows){
  const a=rows.map(r=>Array.from({length:7},(_,i)=>r>>>i&1));
  let sign=1,prior=1;
  for(let i=0;i<6;i++){
    if(!a[i][i]){
      let k=i+1;while(k<7&&!a[k][i])k++;
      if(k===7)return 0;
      [a[i],a[k]]=[a[k],a[i]];sign=-sign;
    }
    const p=a[i][i];
    for(let j=i+1;j<7;j++){
      for(let k=i+1;k<7;k++){
        const n=a[j][k]*p-a[j][i]*a[i][k];
        if(n%prior!==0)throw Error('Nonintegral Bareiss step');
        a[j][k]=n/prior;
      }
      a[j][i]=0;
    }
    prior=p;
  }
  return sign*a[6][6];
}
function canonical(heavy,stab){
  for(const f of stab){
    const s=heavy.map(r=>f[r]).sort((a,b)=>a-b);
    for(let i=0;i<heavy.length;i++){
      if(s[i]<heavy[i])return false;
      if(s[i]>heavy[i])break;
    }
  }
  return true;
}
function compatibleBases(rows,patterns,dimension) {
  const witnesses=Array.from({length:N},()=>[]);
  for(let j=0;j<N;j++)for(let k=0;k<j;k++){
    const slot=rows[j]&rows[k];
    if(slot&&!(slot&(slot-1))) witnesses[31-Math.clz32(slot)].push((1<<j)|(1<<k));
  }
  const bases=[];
  combinations(patterns,dimension,selection=>{
    if(rank2(selection.map(({h})=>h))!==dimension)return;
    const compatible=witnesses.every((choices,s)=>choices.some(pair=>
      selection.every(({h,used})=>(h&(1<<s))!==0 || (used&pair)!==pair)));
    if(compatible)bases.push(selection.map(({h})=>h));
  });
  return bases;
}
const report={}, survivors=[];
for(let heavy=2;heavy<=5;heavy++){
 const unit=N-heavy;
 const log={unitTemplates:0,private:0,det:0,span:0,compatible:0};
 const templates=unitTemplates(unit);
 log.unitTemplates=templates.length;
 for(const {rows:U,stabilizer} of templates)combinations(heavyRows,heavy,H=>{
   const rows=[...U,...H];
   let witness=0;
   for(let j=0;j<N;j++)for(let k=0;k<j;k++){const z=rows[j]&rows[k];if(z&&!(z&(z-1)))witness|=z;}
   if(witness!==FULL)return;
   if(!canonical(H,stabilizer))return;
   log.private++;
   const r=rank2(rows), d=N-r; const det=Math.abs(detBareiss(rows));
   if(det!==2**d)return;
   log.det++;
   const patterns=[];
   for(let h=1;h<=FULL;h++){
     let used=0,good=true;
     for(let j=0;j<N;j++){const m=pop[h&rows[j]];if(m&&m!==2){good=false;break;}if(m)used|=1<<j;}
     if(good)patterns.push({h,used});
   }
   if(rank2(patterns.map(p=>p.h))!==d)return;
   log.span++;
   // A physical conflict cannot be supported by the same old slot.
   // A further conflict cannot make the half patterns stop generating.
   const conflicts=[];
   for(let j=0;j<N;j++)for(let k=0;k<j;k++){
      if(rows[j]&rows[k])continue;
      const f=(1<<j)|(1<<k);
      if(rank2(patterns.filter(p=>(p.used&f)!==f).map(p=>p.h))===d)conflicts.push([k,j]);
   }
   const bases=compatibleBases(rows,patterns,d);
   if(!bases.length)return;
   log.compatible++;
   if(heavy<=3){
     for(const [a,b] of bases){
       if(d!==2 || (a&b)!==0 || (a|b)!==FULL || ![3,4].includes(pop[a]))
         throw Error('The remaining basis does not split the slots into three and four');
       if(H.some(r=>pop[r&a]!==2 || pop[r&b]!==2))
         throw Error('A heavy label is not used by both half patterns');
     }
   }
   if(heavy===4){
     const isolated=FULL^U.reduce((arr,u)=>arr|u,0);
     if(pop[isolated]!==1 || U.some((u,i)=>U.slice(i+1).some(v=>u&v)))
       throw Error('The unit rows do not partition six slots');
     if(H.some(r=>!(r&isolated)) || H.reduce((arr,r)=>arr|r,0)!==FULL)
       throw Error('The heavy owners do not contain the isolated slot and cover all slots');
     if(patterns.some(({used})=> H.some((_,i)=>!(used&(1<<(U.length+i))))))
       throw Error('A half pattern does not saturate every heavy label');
     const required=U.map(u=>u|isolated).sort((a,b)=>a-b).join(',');
     if(d!==3 || bases.some(stack=>[...stack].sort((a,b)=>a-b).join(',')!==required))
       throw Error('The forced three half patterns are not the only generating set');
   }
   survivors.push({heavy,rows,d,patterns,conflicts,bases});
 });
 report[heavy]=log;
}
console.log(JSON.stringify({report,survivors}));
