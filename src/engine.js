/* Theory of Computation Toolkit — engine
 * Καθαρή λογική (χωρίς DOM): αυτόματα, regex, γραμματικές, PDA, Turing, διαμέριση, αναγωγές.
 * Λειτουργεί στον browser (global ToC) και στο Node (require).
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) module.exports = factory();
  else root.ToC = factory();
})(typeof self !== 'undefined' ? self : this, function () {
'use strict';
const EPS = 'ε', SEP = '\u0001';
const K = (q, a) => q + SEP + a;

/* ===================== ΑΥΤΟΜΑΤΑ ===================== */
function newAut(){return{start:null,finals:new Set(),delta:new Map(),states:new Set(),alpha:new Set()}}
function addTr(A,p,a,q){A.states.add(p);A.states.add(q);if(a!==EPS)A.alpha.add(a);const k=K(p,a);if(!A.delta.has(k))A.delta.set(k,new Set());A.delta.get(k).add(q)}
function cloneAut(A){const B=newAut();B.start=A.start;A.finals.forEach(x=>B.finals.add(x));A.states.forEach(x=>B.states.add(x));A.alpha.forEach(x=>B.alpha.add(x));A.delta.forEach((v,k)=>B.delta.set(k,new Set(v)));return B}
function parseAut(text){
  const A=newAut();
  text.split('\n').forEach((raw,ln)=>{
    const line=raw.replace(/\/\/.*$/,'').trim(); if(!line)return; let m;
    if(m=line.match(/^start\s*:?\s*(\S+)$/i)){A.start=m[1];A.states.add(m[1]);return}
    if(m=line.match(/^finals?\s*:?\s*(.*)$/i)){m[1].split(/[\s,]+/).filter(Boolean).forEach(q=>{A.finals.add(q);A.states.add(q)});return}
    const t=line.split(/\s+/);
    if(t.length<3)throw Error(`Γραμμή ${ln+1}: «${raw.trim()}» — περίμενα «από σύμβολο προς».`);
    const syms=t[1].split(',').filter(Boolean), tos=t.slice(2).join(',').split(',').filter(Boolean);
    for(const s of syms)for(const to of tos)addTr(A,t[0],/^(ε|eps)$/i.test(s)?EPS:s,to);
  });
  if(!A.start)throw Error('Λείπει η γραμμή «start q0».');
  return A;
}
function autToText(A){
  const L=['start '+A.start,'final '+[...A.finals].join(' ')];
  for(const q of A.states){const bySym=[...A.delta].filter(([k])=>k.startsWith(q+SEP));
    for(const [k,ts] of bySym)L.push(`${q} ${k.split(SEP)[1]} ${[...ts].join(',')}`)}
  return L.join('\n');
}
function isDeterministic(A){for(const [k,ts] of A.delta){if(k.endsWith(SEP+EPS)||ts.size>1)return false}return true}
function eclose(A,S){const R=new Set(S),st=[...R];while(st.length){const q=st.pop();for(const t of A.delta.get(K(q,EPS))||[])if(!R.has(t)){R.add(t);st.push(t)}}return R}
function move(A,S,a){const R=new Set();for(const q of S)for(const t of A.delta.get(K(q,a))||[])R.add(t);return eclose(A,R)}
function sortedAlpha(A){return [...A.alpha].sort()}
/** Αλφάβητο εργασίας: το Σ του χρήστη αν καλύπτει τα σύμβολα των αυτομάτων, αλλιώς τα σύμβολα των αυτομάτων. */
function alphaFor(sigma, ...auts) {
  const need = new Set(); auts.forEach(A => A.alpha.forEach(x => need.add(x)));
  if (sigma.length && [...need].every(s => sigma.includes(s))) return [...new Set(sigma)];
  return [...need].sort();
}
function toDFA(A,alpha){
  alpha=alpha&&alpha.length?alpha:sortedAlpha(A);
  const ord=new Map([...A.states].map((q,i)=>[q,i]));
  const name=S=>S.size?'{'+[...S].sort((x,y)=>ord.get(x)-ord.get(y)).join(',')+'}':'∅';
  const letter=i=>i<26?String.fromCharCode(65+i):'S'+i;
  const info=new Map(),order=[];
  const reg=S=>{const n=name(S);if(!info.has(n)){info.set(n,{set:S,id:letter(order.length),n});order.push(n)}return info.get(n)};
  const D=newAut(),rows=[];
  const s0=reg(eclose(A,[A.start]));D.start=s0.id;
  for(let i=0;i<order.length;i++){
    const cur=info.get(order[i]);D.states.add(cur.id);
    const row={id:cur.id,set:cur.n,final:[...cur.set].some(x=>A.finals.has(x)),tr:{}};
    if(row.final)D.finals.add(cur.id);
    for(const a of alpha){const nx=reg(move(A,cur.set,a));row.tr[a]=nx.id;addTr(D,cur.id,a,nx.id)}
    rows.push(row);
  }
  alpha.forEach(a=>D.alpha.add(a));
  return{D,rows,alpha};
}
function ensureDFA(A,alpha){
  if(isDeterministic(A)){const D=cloneAut(A);(alpha||[]).forEach(a=>D.alpha.add(a));return D}
  return toDFA(A,alpha).D;
}
const nx=(D,q,a)=>{const s=D.delta.get(K(q,a));return s?[...s][0]:undefined};
function complete(D,alpha){
  const C=cloneAut(D);alpha.forEach(a=>C.alpha.add(a));
  let dead=null;
  for(const q of [...C.states])for(const a of alpha)if(!C.delta.has(K(q,a))){
    if(!dead){dead='dead';while(C.states.has(dead))dead+='_'}
    addTr(C,q,a,dead)}
  if(dead)for(const a of alpha)addTr(C,dead,a,dead);
  return C;
}
function bfsOrder(D,alpha){
  const seen=new Set([D.start]),order=[D.start];
  for(let i=0;i<order.length;i++)for(const a of alpha){const t=nx(D,order[i],a);if(t!==undefined&&!seen.has(t)){seen.add(t);order.push(t)}}
  return order;
}
function complementAut(A,alpha){
  const C=complete(ensureDFA(A,alpha),alpha);
  const F=new Set([...C.states].filter(q=>!C.finals.has(q)));C.finals=F;return C;
}
function deadStates(A){
  const rev=new Map();
  for(const [k,ts] of A.delta){const p=k.split(SEP)[0];for(const t of ts){if(!rev.has(t))rev.set(t,[]);rev.get(t).push(p)}}
  const live=new Set(A.finals),st=[...A.finals];
  while(st.length){const q=st.pop();for(const p of rev.get(q)||[])if(!live.has(p)){live.add(p);st.push(p)}}
  return new Set([...A.states].filter(q=>!live.has(q)));
}
function hideDeadAut(A){
  const d=deadStates(A);d.delete(A.start);if(!d.size)return A;
  const B=newAut();B.start=A.start;A.alpha.forEach(x=>B.alpha.add(x));
  A.states.forEach(q=>{if(!d.has(q))B.states.add(q)});
  A.finals.forEach(q=>B.finals.add(q));
  for(const [k,ts] of A.delta){const [p]=k.split(SEP);if(d.has(p))continue;const f=new Set([...ts].filter(t=>!d.has(t)));if(f.size)B.delta.set(k,f)}
  return B;
}
function minimizeAut(A,alpha){
  const D=complete(ensureDFA(A,alpha),alpha);
  const order=bfsOrder(D,alpha);
  let part=new Map(order.map(q=>[q,D.finals.has(q)?1:0]));
  let count=new Set(part.values()).size;
  for(;;){
    const sig=new Map(),np=new Map();let c=0;
    for(const q of order){const s=part.get(q)+'|'+alpha.map(a=>part.get(nx(D,q,a))).join(',');if(!sig.has(s))sig.set(s,c++);np.set(q,sig.get(s))}
    part=np;if(c===count)break;count=c;
  }
  const cname=new Map();let i=0;
  for(const q of order){const c=part.get(q);if(!cname.has(c))cname.set(c,'M'+(i++))}
  const M=newAut();M.start=cname.get(part.get(D.start));alpha.forEach(a=>M.alpha.add(a));
  for(const q of order){const p=cname.get(part.get(q));M.states.add(p);if(D.finals.has(q))M.finals.add(p);for(const a of alpha)addTr(M,p,a,cname.get(part.get(nx(D,q,a))))}
  return M;
}
function equivalentAut(A,B,alpha){
  const DA=complete(ensureDFA(A,alpha),alpha),DB=complete(ensureDFA(B,alpha),alpha);
  const seen=new Set([DA.start+SEP+DB.start]),q=[[DA.start,DB.start,'']];
  for(let i=0;i<q.length;i++){
    const [x,y,w]=q[i];
    if(DA.finals.has(x)!==DB.finals.has(y))return{eq:false,word:w,inA:DA.finals.has(x)};
    for(const a of alpha){const nx1=nx(DA,x,a),ny=nx(DB,y,a),k=nx1+SEP+ny;if(!seen.has(k)){seen.add(k);q.push([nx1,ny,w+a])}}
  }
  return{eq:true};
}
function enumWords(A,alpha,maxCount,maxLen){
  const D=complete(ensureDFA(A,alpha),alpha),dead=deadStates(D),out=[],q=[['',D.start]];
  for(let i=0;i<q.length&&out.length<maxCount&&i<200000;i++){
    const [w,s]=q[i];
    if(D.finals.has(s))out.push(w);
    if(w.length<maxLen)for(const a of alpha){const t=nx(D,s,a);if(!dead.has(t))q.push([w+a,t])}
  }
  return out;
}
function simulate(A,syms){
  let cur=eclose(A,[A.start]);const tr=[{read:'—',set:cur,rest:syms.join('')}];
  for(let i=0;i<syms.length;i++){cur=move(A,cur,syms[i]);tr.push({read:syms[i],set:cur,rest:syms.slice(i+1).join('')})}
  return{trace:tr,acc:[...cur].some(q=>A.finals.has(q))};
}


/* ===================== REGEX ===================== */
function regexSymbols(src){return [...new Set([...src].filter(c=>!'()+|*εΣ∅@ \t'.includes(c)))].sort()}
function parseRegex(src,alpha){
  src=src.replace(/\s+/g,'');let i=0;
  const union=()=>{const n=[concat()];while(src[i]==='+'||src[i]==='|'){i++;n.push(concat())}return n.length===1?n[0]:{t:'u',c:n}};
  const concat=()=>{const n=[];while(i<src.length&&!')+|'.includes(src[i]))n.push(star());return n.length===0?{t:'e'}:n.length===1?n[0]:{t:'c',c:n}};
  const star=()=>{let a=atom();while(src[i]==='*'){i++;a={t:'s',c:a}}return a};
  const atom=()=>{const c=src[i];
    if(c==='('){i++;const r=union();if(src[i]!==')')throw Error('Λείπει «)» στη θέση '+i);i++;return r}
    if(c==='ε'||c==='@'){i++;return{t:'e'}}
    if(c==='∅'){i++;return{t:'n'}}
    if(c==='Σ'){i++;if(!alpha.length)throw Error('Το Σ χρειάζεται αλφάβητο (πάνω δεξιά).');return alpha.length===1?{t:'l',v:alpha[0]}:{t:'u',c:alpha.map(v=>({t:'l',v}))}}
    if(c===undefined||c==='*')throw Error('Μη έγκυρη έκφραση κοντά στη θέση '+i+(c==='*'?' (άστρο χωρίς τι να επαναληφθεί)':''));
    i++;return{t:'l',v:c}};
  const r=union();if(i<src.length)throw Error('Περίσσεια «)» στη θέση '+i);return r;
}
function regexToNFA(ast){
  const A=newAut();let n=0;const ns=()=>{const s='q'+(n++);A.states.add(s);return s};
  const build=t=>{switch(t.t){
    case 'l':{const s=ns(),f=ns();addTr(A,s,t.v,f);return[s,f]}
    case 'e':{const s=ns(),f=ns();addTr(A,s,EPS,f);return[s,f]}
    case 'n':{const s=ns(),f=ns();return[s,f]}
    case 'c':{const parts=t.c.map(build);for(let i=0;i<parts.length-1;i++)addTr(A,parts[i][1],EPS,parts[i+1][0]);return[parts[0][0],parts[parts.length-1][1]]}
    case 'u':{const s=ns(),parts=t.c.map(build),f=ns();parts.forEach(p=>{addTr(A,s,EPS,p[0]);addTr(A,p[1],EPS,f)});return[s,f]}
    case 's':{const s=ns(),[a,b]=build(t.c),f=ns();addTr(A,s,EPS,a);addTr(A,s,EPS,f);addTr(A,b,EPS,a);addTr(A,b,EPS,f);return[s,f]}}};
  const [s,f]=build(ast);A.start=s;A.finals.add(f);return A;
}
function compileRegex(src, sigma, alphaExtra) {
  const al = sigma && sigma.length ? sigma : regexSymbols(src);
  const N = regexToNFA(parseRegex(src, al));
  const all = [...new Set([...al, ...N.alpha])].sort();
  return { N, alpha: alphaExtra || all };
}

/* ===================== ΓΡΑΜΜΑΤΙΚΕΣ / PDA ===================== */
function parseCFG(text){
  const rules=[];
  text.split('\n').forEach((raw,ln)=>{const line=raw.replace(/\/\/.*$/,'').trim();if(!line)return;
    const m=line.match(/^(\S)\s*(?:->|→)\s*(.*)$/);if(!m)throw Error(`Γραμμή ${ln+1}: περίμενα «Α -> ...».`);
    m[2].split('|').forEach(alt=>{const s=alt.replace(/\s+/g,'');rules.push({l:m[1],r:(s===''||s===EPS)?[]:[...s]})});});
  if(!rules.length)throw Error('Δεν υπάρχουν κανόνες.');
  const nts=new Set(rules.map(r=>r.l)),nul=new Set();
  for(let ch=true;ch;){ch=false;for(const r of rules)if(!nul.has(r.l)&&r.r.every(s=>nul.has(s))){nul.add(r.l);ch=true}}
  return{rules,nts,start:rules[0].l,nul};
}
function earley(G,w){
  const n=w.length,S=Array.from({length:n+1},()=>[]),seen=Array.from({length:n+1},()=>new Set());
  const add=(k,it)=>{const key=it.r+','+it.d+','+it.o;if(!seen[k].has(key)){seen[k].add(key);S[k].push(it)}};
  G.rules.forEach((r,i)=>{if(r.l===G.start)add(0,{r:i,d:0,o:0})});
  for(let k=0;k<=n;k++)for(let i=0;i<S[k].length;i++){
    const it=S[k][i],rule=G.rules[it.r];
    if(it.d<rule.r.length){const sym=rule.r[it.d];
      if(G.nts.has(sym)){G.rules.forEach((r,j)=>{if(r.l===sym)add(k,{r:j,d:0,o:k})});if(G.nul.has(sym))add(k,{r:it.r,d:it.d+1,o:it.o})}
      else if(k<n&&w[k]===sym)add(k+1,{r:it.r,d:it.d+1,o:it.o});
    }else{for(let j=0;j<S[it.o].length;j++){const p=S[it.o][j],pr=G.rules[p.r];if(p.d<pr.r.length&&pr.r[p.d]===rule.l)add(k,{r:p.r,d:p.d+1,o:p.o})}}
  }
  return S[n].some(it=>{const r=G.rules[it.r];return r.l===G.start&&it.d===r.r.length&&it.o===0});
}
function deriveLeftmost(G,w,maxNodes=120000){
  const target=[...w],cap=target.length*2+4,seen=new Set(),q=[{f:[G.start],p:-1,ru:-1}];seen.add(G.start);
  for(let i=0;i<q.length&&i<maxNodes;i++){
    const {f}=q[i];let k=f.findIndex(s=>G.nts.has(s));
    if(k<0){if(f.join('')===w){const path=[];for(let j=i;j>=0;j=q[j].p)path.push(q[j]);return path.reverse()}continue}
    let ok=true;for(let j=0;j<k;j++)if(f[j]!==target[j]){ok=false;break}
    if(!ok||k>target.length)continue;
    G.rules.forEach((r,ri)=>{if(r.l!==f[k])return;const nf=[...f.slice(0,k),...r.r,...f.slice(k+1)];
      if(nf.length>cap)return;if(nf.filter(s=>!G.nts.has(s)).length>target.length)return;
      const key=nf.join('\u0002');if(seen.has(key))return;seen.add(key);q.push({f:nf,p:i,ru:ri})});
  }
  return null;
}
const fstr = f => f.length ? f.join('') : 'ε';
function enumLanguage(G, N) {
  const out = new Set(), seen = new Set([G.start]), q = [[G.start]];
  for (let i = 0; i < q.length && i < 150000; i++) {
    const f = q[i], k = f.findIndex(s => G.nts.has(s));
    if (k < 0) { out.add(f.join('')); continue }
    for (const r of G.rules) {
      if (r.l !== f[k]) continue;
      const nf = [...f.slice(0, k), ...r.r, ...f.slice(k + 1)];
      if (nf.filter(s => !G.nts.has(s)).length > N || nf.length > N + 5) continue;
      const key = nf.join('\u0002'); if (!seen.has(key)) { seen.add(key); q.push(nf) }
    }
  }
  return [...out].sort((a, b) => a.length - b.length || (a < b ? -1 : 1));
}
function grammarToPDAText(G){
  const L=['start p','final q','p ε ε -> q '+G.start];
  G.rules.forEach(r=>L.push(`q ε ${r.l} -> q ${r.r.length?r.r.join(''):'ε'}`));
  const T=new Set();G.rules.forEach(r=>r.r.forEach(s=>{if(!G.nts.has(s))T.add(s)}));
  [...T].forEach(a=>L.push(`q ${a} ${a} -> q ε`));
  return L.join('\n');
}
function parsePDA(text){
  const P={start:null,finals:new Set(),rules:[]};
  text.split('\n').forEach((raw,ln)=>{const line=raw.replace(/\/\/.*$/,'').trim();if(!line)return;let m;
    if(m=line.match(/^start\s*:?\s*(\S+)$/i)){P.start=m[1];return}
    if(m=line.match(/^finals?\s*:?\s*(.*)$/i)){m[1].split(/[\s,]+/).filter(Boolean).forEach(q=>P.finals.add(q));return}
    m=line.match(/^(\S+)\s+(\S+)\s+(\S+)\s*(?:->|→)\s*(\S+)\s+(\S+)$/);if(!m)throw Error(`Γραμμή ${ln+1}: περίμενα «από είσοδος pop -> προς push».`);
    const e=x=>/^(ε|eps)$/i.test(x)?'':x;P.rules.push({p:m[1],a:e(m[2]),pop:e(m[3]),q:m[4],push:e(m[5])})});
  if(!P.start)throw Error('Λείπει η γραμμή «start s».');return P;
}
/** Προσομοίωση PDA (BFS). Αποδοχή: τελική κατάσταση + άδεια στοίβα + όλη η είσοδος διαβασμένη. */
function runPDA(P, w, limit = 60000) {
  const key = c => c.q + '|' + c.i + '|' + c.s, start = { q: P.start, i: 0, s: '', par: -1, r: null };
  const seen = new Set([key(start)]), Q = [start]; let hit = -1;
  for (let n = 0; n < Q.length && n < limit; n++) {
    const c = Q[n];
    if (P.finals.has(c.q) && c.i === w.length && c.s === '') { hit = n; break }
    for (const r of P.rules) {
      if (r.p !== c.q) continue; if (r.a && w[c.i] !== r.a) continue; if (r.pop && c.s[0] !== r.pop) continue;
      const ns = r.push + (r.pop ? c.s.slice(1) : c.s); if (ns.length > 60) continue;
      const nc = { q: r.q, i: c.i + (r.a ? 1 : 0), s: ns, par: n, r }; const k = key(nc);
      if (!seen.has(k)) { seen.add(k); Q.push(nc) }
    }
  }
  if (hit < 0) return { accepted: false, explored: Q.length, path: [] };
  const path = []; for (let j = hit; j >= 0; j = Q[j].par) path.push(Q[j]); path.reverse();
  return { accepted: true, explored: Q.length, path };
}

/* ===================== ΘΕΩΡΗΜΑ ΑΝΤΛΗΣΗΣ ===================== */
const isPrime = n => { if (n < 2) return false; for (let i = 2; i * i <= n; i++) if (n % i === 0) return false; return true };
const LANGS = [
  { name: '{aⁿbⁿcⁿ : n ≥ 0}', w: n => 'a'.repeat(n) + 'b'.repeat(n) + 'c'.repeat(n), inL: s => { const m = s.match(/^(a*)(b*)(c*)$/); return !!m && m[1].length === m[2].length && m[2].length === m[3].length } },
  { name: '{aⁿbⁿc²ⁿ : n ≥ 1}', w: n => 'a'.repeat(n) + 'b'.repeat(n) + 'c'.repeat(2 * n), inL: s => { const m = s.match(/^(a+)(b+)(c+)$/); return !!m && m[2].length === m[1].length && m[3].length === 2 * m[1].length } },
  { name: '{aⁿbⁿ : n ≥ 0}  (δεν είναι κανονική, αλλά είναι CFL)', cfl: true, w: n => 'a'.repeat(n) + 'b'.repeat(n), inL: s => { const m = s.match(/^(a*)(b*)$/); return !!m && m[1].length === m[2].length } },
  { name: '{aᵖ : p πρώτος}', w: n => { let p = Math.max(2, n); while (!isPrime(p)) p++; return 'a'.repeat(p) }, inL: s => /^a*$/.test(s) && isPrime(s.length) },
  { name: '{aⁿ² : n ≥ 0}', w: n => 'a'.repeat(n * n), inL: s => { if (!/^a*$/.test(s)) return false; const r = Math.round(Math.sqrt(s.length)); return r * r === s.length } },
  { name: '{ww : w ∈ {a,b}*}', w: n => 'a'.repeat(n) + 'b' + 'a'.repeat(n) + 'b', inL: s => s.length % 2 === 0 && s.slice(0, s.length / 2) === s.slice(s.length / 2) && /^[ab]*$/.test(s) },
  { name: '{aⁿb²ⁿ : n ≥ 0}  (είναι CFL)', cfl: true, w: n => 'a'.repeat(n) + 'b'.repeat(2 * n), inL: s => { const m = s.match(/^(a*)(b*)$/); return !!m && m[2].length === 2 * m[1].length } },
];
function pumpWord(parts, k, mode) { return mode === 'reg' ? parts[0] + parts[1].repeat(k) + parts[2] : parts[0] + parts[1].repeat(k) + parts[2] + parts[3].repeat(k) + parts[4] }
function splitParts(w, cuts, mode) { return mode === 'reg' ? [w.slice(0, cuts[0]), w.slice(cuts[0], cuts[1]), w.slice(cuts[1])] : [w.slice(0, cuts[0]), w.slice(cuts[0], cuts[1]), w.slice(cuts[1], cuts[2]), w.slice(cuts[2], cuts[3]), w.slice(cuts[3])] }
/** Δοκιμάζει όλους τους έγκυρους διαχωρισμούς της w. mode: 'reg' (xyz) ή 'cfl' (uvxyz). */
function pumpSearch(L, w, mode, n, lim) {
  const N = w.length, surv = [], fails = []; let total = 0, survCount = 0;
  const ks = [0, 2, 3, 4, 5]; for (let k = 6; k <= N + 2; k++) ks.push(k);
  const test = cuts => {
    const parts = splitParts(w, cuts, mode); total++;
    for (const k of ks) { const p = pumpWord(parts, k, mode); if (!L.inL(p)) { if (fails.length < 8) fails.push({ parts, k, p }); return } }
    survCount++; if (surv.length < 12) surv.push(parts);
  };
  if (mode === 'reg') { for (let i = 0; i <= N; i++) for (let j = i + 1; j <= N; j++) { if (lim && j > n) continue; test([i, j]) } }
  else for (let i = 0; i <= N; i++) for (let j = i; j <= N; j++) for (let k = j; k <= N; k++) for (let l = k; l <= N; l++) { if (j - i + l - k === 0) continue; if (lim && l - i > n) continue; test([i, j, k, l]) }
  return { total, surv, survCount, fails };
}

/* ===================== TURING ===================== */
function parseTM(text){
  const R=new Map();let start=null;
  text.split('\n').forEach((raw,ln)=>{const line=raw.replace(/\/\/.*$/,'').trim();if(!line)return;let m;
    if(m=line.match(/^start\s*:?\s*(\S+)$/i)){start=m[1];return}
    m=line.match(/^(\S+)\s+(\S)\s*(?:->|→)\s*(\S+)\s+(\S)$/);if(!m)throw Error(`Γραμμή ${ln+1}: περίμενα «q σύμβολο -> q' ενέργεια».`);
    R.set(m[1]+SEP+m[2],{q:m[3],a:m[4]});if(!start)start=m[1]});
  if(!start)throw Error('Δεν υπάρχουν μεταβάσεις.');return{R,start};
}
/** conv: 'slides' (#w# με κεφαλή στο δεξί #) ή 'left' (κεφαλή στο πρώτο σύμβολο). */
function runTM(T, inp, conv, max) {
  let tape = conv === 'slides' ? ['#', ...inp, '#'] : (inp ? [...inp] : ['#']);
  let h = conv === 'slides' ? tape.length - 1 : 0, q = T.start, steps = 0, status = 'ok';
  const fmt = () => { let end = tape.length; while (end > h + 1 && tape[end - 1] === '#') end--; return tape.slice(0, end).map((c, i) => i === h ? `[${c}]` : c).join('') };
  const lines = [`${String(0).padStart(3)}: ${q.padEnd(4)} │ ${fmt()}`];
  while (q !== 'h' && steps < max) {
    const t = T.R.get(q + SEP + (tape[h] || '#'));
    if (!t) { status = 'stuck'; break }
    if (t.a === 'L') { if (h === 0) { status = 'left'; break } h-- }
    else if (t.a === 'R') { h++; if (h >= tape.length) tape.push('#') }
    else tape[h] = t.a;
    q = t.q; steps++; lines.push(`${String(steps).padStart(3)}: ${q.padEnd(4)} │ ${fmt()}`);
  }
  if (q !== 'h' && status === 'ok') status = 'limit';
  return { lines, status, steps, q, sym: tape[h] || '#', result: tape.join('').replace(/#+$/, '').replace(/^#+/, '') };
}

/* ===================== ΔΙΑΜΕΡΙΣΗ ===================== */
/** Αλγόριθμος με τα σύνολα B(i). Επιστρέφει βήματα, και (αν υπάρχει) αλυσίδα ανάκτησης και τα δύο υποσύνολα. */
function solvePartition(a) {
  const S = a.reduce((x, y) => x + y, 0);
  if (S % 2) return { sum: S, odd: true };
  const H = S / 2, B = [[]], Bs = [new Set()], steps = []; let found = -1, ops = 0;
  for (let i = 1; i <= a.length; i++) {
    const prev = B[i - 1], cur = [...prev], cs = new Set(prev), fresh = [], ai = a[i - 1];
    const tryAdd = v => { ops++; if (v <= H && !cs.has(v)) { cs.add(v); cur.push(v); fresh.push(v) } };
    tryAdd(ai); prev.forEach(b => tryAdd(b + ai));
    B.push(cur); Bs.push(cs); steps.push({ i, ai, cur, fresh });
    if (cs.has(H)) { found = i; break }
  }
  if (found < 0) return { sum: S, H, steps, found, ops };
  let v = H, j = found; const used = [], chain = [];
  while (v > 0 && j >= 1) {
    if (j > 1 && Bs[j - 1].has(v)) { j--; continue }
    const rest = v - a[j - 1]; chain.push({ v, ai: a[j - 1], rest, level: j }); used.push(j - 1); v = rest; j--;
  }
  const usedSet = new Set(used);
  return { sum: S, H, steps, found, ops, chain, part1: used.map(i => a[i]), part2: a.filter((_, i) => !usedSet.has(i)) };
}

/* ===================== ΑΝΑΓΩΓΕΣ ===================== */
function redInfer(r12,r21,facts){
  const f=new Set(facts);let ch=true;
  while(ch){ch=false;const add=x=>{if(!f.has(x)){f.add(x);ch=true}};
    if(r12){if(f.has('1u'))add('2u');if(f.has('2d'))add('1d')}
    if(r21){if(f.has('2u'))add('1u');if(f.has('1d'))add('2d')}}
  return f;
}
const FACT={'1d':'η L₁ είναι αποφασίσιμη','1u':'η L₁ είναι μη αποφασίσιμη','2d':'η L₂ είναι αποφασίσιμη','2u':'η L₂ είναι μη αποφασίσιμη'};
function redText(r12,r21,fact,lang){const f=redInfer(r12,r21,[fact]);const got=[...f].filter(x=>x!==fact&&x[0]===lang);
  if(!got.length)return 'Δεν βγαίνει κανένα συμπέρασμα.';return got.map(x=>FACT[x][0].toUpperCase()+FACT[x].slice(1)+'.').join(' ')}

return {
  EPS, SEP, K, newAut, addTr, cloneAut, parseAut, autToText, isDeterministic, eclose, move, sortedAlpha, alphaFor,
  toDFA, ensureDFA, nx, complete, bfsOrder, complementAut, deadStates, hideDeadAut, minimizeAut, equivalentAut, enumWords, simulate,
  regexSymbols, parseRegex, regexToNFA, compileRegex,
  parseCFG, earley, deriveLeftmost, fstr, enumLanguage, grammarToPDAText, parsePDA, runPDA,
  isPrime, LANGS, pumpWord, splitParts, pumpSearch,
  parseTM, runTM, solvePartition, redInfer, FACT, redText,
};
});
