/* Διεπαφή (DOM). Η λογική βρίσκεται στο engine.js. */
'use strict';
const {
  EPS, SEP, parseAut, autToText, isDeterministic, toDFA, complementAut, minimizeAut, enumWords, simulate, hideDeadAut, equivalentAut,
  parseCFG, earley, deriveLeftmost, fstr, enumLanguage, grammarToPDAText, parsePDA, runPDA,
  LANGS, pumpWord, splitParts, pumpSearch, parseTM, runTM, solvePartition, redText, FACT,
} = ToC;

const $ = (s, r = document) => r.querySelector(s), $$ = (s, r = document) => [...r.querySelectorAll(s)];
const esc = s => String(s).replace(/[&<>"]/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' }[c]));
function show(id, fn) { const el = $('#' + id); try { el.innerHTML = fn() } catch (e) { el.innerHTML = '<div class="err">' + esc(e.message) + '</div>'; console.error(e) } }
function fillSelect(sel, items, onchange) { sel.innerHTML = items.map((x, i) => `<option value="${i}">${esc(x.name)}</option>`).join(''); sel.onchange = () => onchange(items[sel.value]) }
function wordSyms(w) { w = w.trim(); if (w === '' || w === EPS || w === 'eps') return []; return /\s/.test(w) ? w.split(/\s+/) : [...w] }
const showW = w => w === '' ? 'ε' : w;
const parseSigma = () => $('#sigma').value.split(/[\s,]+/).filter(Boolean);
const alphaFor = (...auts) => ToC.alphaFor(parseSigma(), ...auts);
const compileRegex = (src, extra) => ToC.compileRegex(src, parseSigma(), extra);

/* ---------- ΣΧΕΔΙΑΣΗ SVG ---------- */
let svgCounter=0;
function drawAut(A,active){
  const id='mk'+(svgCounter++),R=22;
  const states=[...A.states];if(!states.length)return '<i>κενό αυτόματο</i>';
  const E=new Map();
  for(const [k,ts] of A.delta){const [p,a]=k.split(SEP);for(const t of ts){const kk=p+SEP+t;if(!E.has(kk))E.set(kk,[]);E.get(kk).push(a)}}
  const adj=new Map(states.map(q=>[q,[]]));for(const kk of E.keys()){const [p,t]=kk.split(SEP);adj.get(p).push(t)}
  const lvl=new Map();
  if(A.start&&adj.has(A.start)){lvl.set(A.start,0);const q=[A.start];for(let i=0;i<q.length;i++)for(const t of adj.get(q[i]))if(!lvl.has(t)){lvl.set(t,lvl.get(q[i])+1);q.push(t)}}
  const extra=lvl.size?Math.max(...lvl.values())+1:0;
  states.forEach(q=>{if(!lvl.has(q))lvl.set(q,extra)});
  const cols=[];states.forEach(q=>{const l=lvl.get(q);(cols[l]=cols[l]||[]).push(q)});
  const GX=135,GY=100,maxRows=Math.max(...cols.filter(Boolean).map(c=>c.length));
  const pos=new Map(),yc=85+(maxRows-1)*GY/2;
  cols.forEach((c,l)=>{if(!c)return;c.forEach((q,r)=>pos.set(q,{x:85+l*GX,y:yc+(r-(c.length-1)/2)*GY,l,r}))});
  const W=85+(cols.length-1)*GX+85,H=yc+(maxRows-1)*GY/2+65;
  let s=`<svg width="${W}" height="${H}" viewBox="0 0 ${W} ${H}" xmlns="http://www.w3.org/2000/svg" font-family="system-ui,sans-serif"><defs><marker id="${id}" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto"><path d="M0 0L10 5L0 10z" fill="currentColor"/></marker></defs>`;
  for(const [kk,labs] of E){
    const [p,t]=kk.split(SEP),P0=pos.get(p),T0=pos.get(t);
    const lab=esc([...new Set(labs)].sort().join(','));
    if(p===t){
      s+=`<path d="M${P0.x-12} ${P0.y-18} C${P0.x-34} ${P0.y-70} ${P0.x+34} ${P0.y-70} ${P0.x+12} ${P0.y-18}" fill="none" stroke="currentColor" stroke-width="1.4" marker-end="url(#${id})"/><text x="${P0.x}" y="${P0.y-60}" text-anchor="middle" font-size="13" fill="currentColor">${lab}</text>`;continue}
    const dx=T0.x-P0.x,dy=T0.y-P0.y,len=Math.hypot(dx,dy),n={x:-dy/len,y:dx/len};
    const rev=E.has(t+SEP+p),skip=Math.abs(T0.l-P0.l)>=2||(T0.l===P0.l&&Math.abs(T0.r-P0.r)>1);
    const off=rev?24:(skip?48*(states.indexOf(p)<states.indexOf(t)?1:-1):0);
    const mid={x:(P0.x+T0.x)/2,y:(P0.y+T0.y)/2},C={x:mid.x+n.x*off*2,y:mid.y+n.y*off*2};
    const u1={x:(C.x-P0.x),y:(C.y-P0.y)},l1=Math.hypot(u1.x,u1.y),u2={x:(C.x-T0.x),y:(C.y-T0.y)},l2=Math.hypot(u2.x,u2.y);
    const Ps={x:P0.x+u1.x/l1*R,y:P0.y+u1.y/l1*R},Qs={x:T0.x+u2.x/l2*(R+3),y:T0.y+u2.y/l2*(R+3)};
    s+=`<path d="M${Ps.x} ${Ps.y} Q${C.x} ${C.y} ${Qs.x} ${Qs.y}" fill="none" stroke="currentColor" stroke-width="1.4" marker-end="url(#${id})"/>`;
    const B={x:(Ps.x+2*C.x+Qs.x)/4,y:(Ps.y+2*C.y+Qs.y)/4},sg=off>=0?1:-1;
    s+=`<text x="${B.x+n.x*sg*11}" y="${B.y+n.y*sg*11+4}" text-anchor="middle" font-size="13" fill="currentColor">${lab}</text>`;
  }
  for(const q of states){
    const p=pos.get(q);
    s+=`<circle cx="${p.x}" cy="${p.y}" r="${R}" fill="${active&&active.has(q)?'var(--hl)':'var(--card)'}" stroke="${active&&active.has(q)?'var(--acc)':'currentColor'}" stroke-width="${active&&active.has(q)?3.2:1.6}"/>`;
    if(A.finals.has(q))s+=`<circle cx="${p.x}" cy="${p.y}" r="${R-4}" fill="none" stroke="currentColor" stroke-width="1.3"/>`;
    s+=`<text x="${p.x}" y="${p.y+4}" text-anchor="middle" font-size="${q.length>4?10:13}" fill="currentColor">${esc(q)}</text>`;
  }
  if(A.start&&pos.has(A.start)){const p=pos.get(A.start);s+=`<line x1="${p.x-R-30}" y1="${p.y}" x2="${p.x-R-2}" y2="${p.y}" stroke="currentColor" stroke-width="1.5" marker-end="url(#${id})"/>`}
  return s+'</svg>';
}
function autBlock(title,A,note=''){
  const shown=($('#hideDead').checked&&isDeterministic(A))?hideDeadAut(A):A;
  const hidden=shown!==A;
  return `<div class="blk"><h3>${esc(title)}</h3><div class="svgw">${drawAut(shown)}</div>
  <p class="mut">${A.states.size} καταστάσεις${hidden?' (εμφανίζονται '+shown.states.size+', χωρίς την παγίδα)':''}, ${A.finals.size} τελικές. ${note}</p>
  <details><summary>Κείμενο αυτομάτου (αντιγραφή)</summary><textarea readonly rows="${Math.min(14,shown.delta.size+3)}">${esc(autToText(shown))}</textarea></details></div>`;
}
function dfaTable(rows,alpha,A){
  let h=`<table><tr><th>Υποσύνολο ΜΠΑ</th><th>Κατάσταση ΑΠΑ</th>${alpha.map(a=>`<th>${esc(a)}</th>`).join('')}</tr>`;
  for(const r of rows)h+=`<tr><td class="l">${esc(r.set)}</td><td>${r.id===rows[0].id?'→ ':''}${r.final?'<b>*</b> ':''}${r.id}</td>${alpha.map(a=>`<td>${r.tr[a]}</td>`).join('')}</tr>`;
  return h+'</table><p class="mut">→ αρχική, * τελική (περιέχει τελική του ΜΠΑ). Μόνο οι <b>προσβάσιμες</b> καταστάσεις.</p>';
}

/* ----- handlers καρτέλας Αυτόματα ----- */
const getAut=()=>parseAut($('#autText').value);
function autDraw(){show('autOut',()=>{const A=getAut();return autBlock(isDeterministic(A)?'Αυτόματο (αιτιοκρατικό)':'Αυτόματο (μη αιτιοκρατικό'+([...A.delta.keys()].some(k=>k.endsWith(SEP+EPS))?', με ε-μεταβάσεις':'')+')',A)})}
function autToDFA(){show('autOut',()=>{const A=getAut(),al=alphaFor(A),{D,rows}=toDFA(A,al);
  return `<h3>Κατασκευή υποσυνόλων (Σ = {${al.join(', ')}})</h3>`+dfaTable(rows,al,A)+autBlock('Ισοδύναμο ΑΠΑ',D)})}
function autComplement(){show('autOut',()=>{const A=getAut(),al=alphaFor(A),C=complementAut(A,al);
  return autBlock('Συμπλήρωμα Σ* − L (Σ = {'+al.join(', ')+'})',C,'Έγινε πρώτα ΑΠΑ και συμπλήρωση μεταβάσεων, μετά εναλλαγή τελικών/μη τελικών.')})}
function autMin(){show('autOut',()=>{const A=getAut(),al=alphaFor(A),M=minimizeAut(A,al);
  return autBlock('Ελάχιστο ΑΠΑ',M,'Το πλήθος καταστάσεων περιλαμβάνει την παγίδα αν υπάρχει.')})}
function autWords(){show('autOut',()=>{const A=getAut(),al=alphaFor(A),w=enumWords(A,al,40,10);
  return `<h3>Πρώτες λέξεις της γλώσσας (κατά μήκος)</h3><div class="chips">${w.length?w.map(x=>`<span>${esc(showW(x))}</span>`).join(''):'<i>καμία λέξη μήκους ≤ 10</i>'}</div>`})}
let runSt=null;
function autRun(){show('autOut',()=>{const A=getAut(),syms=wordSyms($('#autWord').value),r=simulate(A,syms);
  runSt={A,syms,r,k:0};return runRender()})}
function runRender(){
  const {A,syms,r,k}=runSt,last=r.trace.length-1;
  let h=`<h3>Εκτέλεση με w = ${esc(showW(syms.join('')))}</h3>
  <div class="row"><button class="b s" data-action="runPrev"${k===0?' disabled':''}>◀ Προηγούμενο</button><button class="b" data-action="runNext"${k===last?' disabled':''}>Επόμενο βήμα ▶</button><button class="b s" data-action="runAll"${k===last?' disabled':''}>Όλα</button><button class="b s" data-action="runReset"${k===0?' disabled':''}>↺ Από την αρχή</button><span class="mut">βήμα ${k} / ${last}</span></div>`;
  h+=`<div class="svgw">${drawAut(A,r.trace[k].set)}</div><p class="mut">Η κίτρινη/έντονη κατάσταση είναι η τρέχουσα (σύνολο καταστάσεων αν το αυτόματο είναι μη αιτιοκρατικό).</p>`;
  h+='<table><tr><th>βήμα</th><th>διαβάστηκε</th><th>τρέχουσες καταστάσεις</th><th>συνολική κατάσταση (q, αδιάβαστο)</th></tr>';
  r.trace.slice(0,k+1).forEach((t,i)=>{const st=[...t.set];h+=`<tr${i===k?' style="background:var(--hl)"':''}><td>${i}</td><td>${esc(t.read)}</td><td>${st.length?'{'+esc(st.join(', '))+'}':'∅ (πέθανε)'}</td><td>(${st.length?esc(st.join(',')):'∅'}, ${esc(t.rest||'ε')})</td></tr>`});
  h+='</table>';
  if(!syms.length)h+='<p class="hint">💡 Το πεδίο «Έλεγχος λέξης» είναι κενό, άρα η λέξη είναι η κενή (ε) και υπάρχει μόνο το βήμα 0. Γράψε μια λέξη (π.χ. <code>abab</code>) και ξαναπάτησε «Εκτέλεση βήμα-βήμα» για να προχωράς με «Επόμενο βήμα».</p>';
  if(k===last)h+=`<p>${r.acc?'<span class="ok">✔ Η λέξη γίνεται δεκτή</span> — κάποια διαδρομή καταλήγει σε τελική κατάσταση.':'<span class="bad">✘ Η λέξη απορρίπτεται</span> — καμία διαδρομή δεν καταλήγει σε τελική.'}</p>`;
  return h}
const runGo=f=>{if(!runSt)return;f(runSt);show('autOut',runRender)};
const runNext=()=>runGo(s=>{if(s.k<s.r.trace.length-1)s.k++}),runPrev=()=>runGo(s=>{if(s.k>0)s.k--}),runAll=()=>runGo(s=>{s.k=s.r.trace.length-1}),runReset=()=>runGo(s=>{s.k=0});

/* ===================== REGEX ===================== */
function reNFA(){show('reOut',()=>{const {N}=compileRegex($('#reText').value);
  return autBlock('ΜΠΑ με ε-μεταβάσεις (κατασκευή Thompson)',N,'Ένωση, παράθεση και άστρο υλοποιούνται με νέες αρχικές/τελικές καταστάσεις και ε-βέλη.')})}
function reDFA(){show('reOut',()=>{const {N,alpha}=compileRegex($('#reText').value),{D,rows}=toDFA(N,alpha);
  return '<h3>Κατασκευή υποσυνόλων με ECLOSE</h3>'+dfaTable(rows,alpha,N)+autBlock('ΑΠΑ',D)})}
function reMin(){show('reOut',()=>{const {N,alpha}=compileRegex($('#reText').value),M=minimizeAut(N,alpha);
  return autBlock('Ελάχιστο ΑΠΑ της έκφρασης',M,'Αυτό είναι το «σωστό μέγεθος» που πρέπει να περιμένεις για ΑΠΑ της γλώσσας.')})}
function reWords(){show('reOut',()=>{const {N,alpha}=compileRegex($('#reText').value),w=enumWords(N,alpha,50,10);
  return `<h3>Πρώτες λέξεις (κατά μήκος)</h3><div class="chips">${w.length?w.map(x=>`<span>${esc(showW(x))}</span>`).join(''):'<i>καμία λέξη μήκους ≤ 10</i>'}</div>`})}
function reTest(){show('reOut',()=>{const {N}=compileRegex($('#reText').value),syms=wordSyms($('#reWord').value),r=simulate(N,syms);
  return `<p>Η λέξη <b>${esc(showW(syms.join('')))}</b> ${r.acc?'<span class="ok">ανήκει</span>':'<span class="bad">δεν ανήκει</span>'} στη γλώσσα.</p>`})}
function eqReport(res,nameA,nameB){
  if(res.eq)return `<p class="ok">✔ Ισοδύναμες: περιγράφουν ακριβώς την ίδια γλώσσα.</p>`;
  return `<p class="bad">✘ Δεν είναι ισοδύναμες.</p><p>Αντιπαράδειγμα: η λέξη <b>${esc(showW(res.word))}</b> ανήκει ${res.inA?`στην ${esc(nameA)} αλλά όχι στην ${esc(nameB)}`:`στην ${esc(nameB)} αλλά όχι στην ${esc(nameA)}`}.</p>`;
}
function reEquiv(){show('reOut',()=>{const s1=$('#reText').value,s2=$('#reText2').value;if(!s2.trim())throw Error('Γράψε δεύτερη έκφραση.');
  const a=compileRegex(s1),b=compileRegex(s2),al=alphaFor(a.N,b.N);
  return '<h3>Έλεγχος ισοδυναμίας εκφράσεων</h3>'+eqReport(equivalentAut(a.N,b.N,al),'1η έκφραση','2η έκφραση')})}
function reVsAut(){show('reOut',()=>{const a=compileRegex($('#reText').value),B=getAut(),al=alphaFor(a.N,B);
  return '<h3>Έκφραση vs αυτόματο της καρτέλας «Αυτόματα»</h3>'+eqReport(equivalentAut(a.N,B,al),'έκφραση','αυτόματο')})}

/* ===================== ΓΡΑΜΜΑΤΙΚΕΣ / PDA ===================== */
function cfgTest(){show('cfgOut',()=>{const G=parseCFG($('#cfgText').value),w=$('#cfgWord').value.trim().replace(/^ε$/,'');
  const acc=earley(G,w);let h=`<h3>w = ${esc(showW(w))}</h3><p>${acc?'<span class="ok">✔ w ∈ L(G)</span>':'<span class="bad">✘ w ∉ L(G)</span>'}</p>`;
  if(acc){const d=deriveLeftmost(G,w);
    if(d)h+=`<p><b>Αριστερότερη παραγωγή</b> (${d.length-1} βήματα):</p><pre>${d.map((x,i)=>(i?'⇒ ':'   ')+esc(fstr(x.f))+(i?`      [${esc(G.rules[x.ru].l)} → ${esc(fstr(G.rules[x.ru].r))}]`:'')).join('\n')}</pre>`;
    else h+='<p class="mut">Δεν βρέθηκε παραγωγή μέσα στο όριο αναζήτησης (η λέξη όμως ανήκει στη γλώσσα).</p>'}
  return h})}
function cfgEnum() {
  show('cfgOut', () => {
    const G = parseCFG($('#cfgText').value), N = Math.min(10, Math.max(0, parseInt($('#cfgN').value) || 6)), L = enumLanguage(G, N);
    return `<h3>Λέξεις μήκους ≤ ${N}</h3><div class="chips">${L.length ? L.slice(0, 80).map(x => `<span>${esc(showW(x))}</span>`).join('') : '<i>καμία</i>'}</div>${L.length > 80 ? '<p class="mut">(εμφανίζονται οι πρώτες 80)</p>' : ''}`;
  });
}
function cfgToPDA(){show('cfgOut',()=>{const G=parseCFG($('#cfgText').value),t=grammarToPDAText(G);$('#pdaText').value=t;
  return `<h3>PDA που προκύπτει</h3><pre>${esc(t)}</pre><p class="mut">Το έβαλα στον προσομοιωτή PDA δεξιά: δώσε λέξη και πάτα «Εκτέλεση» για να δεις τη στοίβα βήμα-βήμα. Κανόνες: (p,ε,ε)→(q,S), (q,ε,A)→(q,x) για κάθε A→x, (q,a,a)→(q,ε).</p>`})}
function pdaRun() {
  show('cfgOut', () => {
    const P = parsePDA($('#pdaText').value), w = $('#pdaWord').value.trim().replace(/^ε$/, ''), r = runPDA(P, w);
    const h = `<h3>PDA με w = ${esc(showW(w))}</h3>`;
    if (!r.accepted) return h + `<p class="bad">✘ Απορρίπτεται</p><p class="mut">Εξετάστηκαν ${r.explored} συνολικές καταστάσεις και καμία δεν ήταν δεκτή (τελική κατάσταση + άδεια στοίβα + όλη η είσοδος).</p>`;
    return h + `<p class="ok">✔ Γίνεται δεκτή</p><table><tr><th>βήμα</th><th>κατάσταση</th><th>αδιάβαστο</th><th>στοίβα (κορυφή αριστερά)</th><th>κανόνας</th></tr>` +
      r.path.map((c, i) => `<tr><td>${i}</td><td>${esc(c.q)}</td><td>${esc(w.slice(c.i) || 'ε')}</td><td>${esc(c.s || 'ε')}</td><td class="l">${c.r ? esc(`(${c.r.p}, ${c.r.a || 'ε'}, ${c.r.pop || 'ε'}) → (${c.r.q}, ${c.r.push || 'ε'})`) : '—'}</td></tr>`).join('') + '</table>';
  });
}

/* ===================== ΘΕΩΡΗΜΑ ΑΝΤΛΗΣΗΣ ===================== */
function pumpCtx(){const L=LANGS[$('#pmLang').value],n=Math.max(1,parseInt($('#pmN').value)||3),w=L.w(n),mode=$('#pmMode').value;
  if(w.length>40)throw Error(`Η λέξη έχει ${w.length} γράμματα· μείωσε το n (όριο 40) για να προλάβει ο έλεγχος.`);return{L,n,w,mode,lim:$('#pmLim').checked}}
function fmtSplit(parts,mode){const names=mode==='reg'?['x','y','z']:['u','v','x','y','z'];return parts.map((p,i)=>`<b>${names[i]}</b>=${esc(p||'ε')}`).join(' &nbsp;')}
function pumpAuto() {
  show('pmOut', () => {
    const { L, n, w, mode, lim } = pumpCtx(), N = w.length, r = pumpSearch(L, w, mode, n, lim);
    let h = `<h3>w = ${esc(w)} &nbsp;(μήκος ${N}, n = ${n})</h3><p>${r.total} έγκυροι διαχωρισμοί ${mode === 'reg' ? '(y ≠ ε)' : '(|v|+|y| > 0)'}${lim ? ' με τον περιορισμό μήκους' : ''}.</p>`;
    if (r.survCount === 0) h += `<p class="ok">Κανένας διαχωρισμός δεν αντλείται για όλα τα k ⇒ για αυτή τη λέξη το θεώρημα αποτυγχάνει.</p><p class="mut">Αυτό είναι ένδειξη, όχι απόδειξη: η απόδειξη χρειάζεται επιχείρημα για <b>τυχαίο n</b> (περιπτώσεις: η αντλούμενη υπολέξη έχει 2 είδη γραμμάτων ⇒ ανακάτεμα, ή ένα είδος ⇒ χαλάει η ισορροπία).</p>`;
    else h += `<p class="bad">${r.survCount} διαχωρισμοί επιβιώνουν σε όλα τα k που δοκιμάστηκαν.</p><p class="mut">Άρα με αυτή τη λέξη δεν προκύπτει αντίφαση${L.cfl && mode === 'cfl' ? ' (και πράγματι η γλώσσα είναι CFL, οπότε δεν μπορεί να αποδειχθεί το αντίθετο)' : '· δοκίμασε άλλη λέξη'}.</p><div class="chips">${r.surv.map(p => `<span>${fmtSplit(p, mode)}</span>`).join('<br>')}</div>`;
    if (r.fails.length) h += `<h3>Παραδείγματα διαχωρισμών που αποτυγχάνουν</h3><table><tr><th>διαχωρισμός</th><th>k</th><th>λέξη μετά την άντληση</th><th>∈ L;</th></tr>${r.fails.map(f => `<tr><td class="l">${fmtSplit(f.parts, mode)}</td><td>${f.k}</td><td class="l">${esc(f.p.length > 60 ? f.p.slice(0, 57) + '…' : f.p || 'ε')}</td><td class="bad">✘</td></tr>`).join('')}</table>`;
    return h;
  });
}
function pumpManual(){show('pmOut',()=>{const {L,n,w,mode}=pumpCtx(),cuts=$('#pmCuts').value.split(/[\s,]+/).filter(Boolean).map(Number),need=mode==='reg'?2:4;
  if(cuts.length!==need||cuts.some(x=>!Number.isInteger(x)||x<0||x>w.length)||cuts.some((x,i)=>i&&x<cuts[i-1]))throw Error(`Δώσε ${need} αύξουσες θέσεις κοψίματος από 0 έως ${w.length} (w = ${w}).`);
  const parts=splitParts(w,cuts,mode);
  if(mode==='reg'&&!parts[1])throw Error('Στις κανονικές πρέπει y ≠ ε.');if(mode==='cfl'&&!parts[1]&&!parts[3])throw Error('Πρέπει |v|+|y| > 0.');
  let h=`<h3>w = ${esc(w)}</h3><p>${fmtSplit(parts,mode)}</p><table><tr><th>k</th><th>${mode==='reg'?'xyᵏz':'uvᵏxyᵏz'}</th><th>∈ L;</th></tr>`;
  for(let k=0;k<=5;k++){const p=pumpWord(parts,k,mode),ok=L.inL(p);h+=`<tr><td>${k}</td><td class="l">${esc(p.length>70?p.slice(0,67)+'…':p||'ε')}</td><td class="${ok?'ok':'bad'}">${ok?'✔':'✘'}</td></tr>`}
  return h+'</table>'})}

/* ===================== TURING ===================== */
function tmRun() {
  show('tmOut', () => {
    const T = parseTM($('#tmText').value), max = Math.max(1, parseInt($('#tmMax').value) || 500), r = runTM(T, $('#tmInput').value.trim(), $('#tmConv').value, max);
    const msg = {
      ok: `<span class="ok">✔ Τερμάτισε (h) μετά από ${r.steps} βήματα.</span> Αποτέλεσμα στην ταινία: <b>${esc(r.result || '(κενή)')}</b>`,
      stuck: `<span class="bad">✘ Κρέμασε</span>: δεν υπάρχει μετάβαση για (${esc(r.q)}, ${esc(r.sym)}).`,
      left: '<span class="bad">✘ Κρέμασε</span>: η κεφαλή βγήκε αριστερά από την ταινία.',
      limit: `<span class="bad">Δεν τερμάτισε μέσα σε ${max} βήματα</span> (πιθανώς δεν τερματίζει ποτέ).`,
    }[r.status];
    const L = r.lines;
    return `<h3>Εκτέλεση</h3><p>${msg}</p><pre>${esc(L.slice(0, 400).join('\n'))}${L.length > 400 ? '\n… (' + (L.length - 400) + ' ακόμα γραμμές)' : ''}</pre><p class="mut">Η κεφαλή φαίνεται ως [σύμβολο]. Μορφή: βήμα: κατάσταση │ ταινία.</p>`;
  });
}

/* ===================== ΔΙΑΜΕΡΙΣΗ ===================== */
function partRun() {
  show('partOut', () => {
    const a = $('#partIn').value.split(/[\s,;]+/).filter(Boolean).map(Number);
    if (!a.length || a.some(x => !Number.isInteger(x) || x < 0)) throw Error('Δώσε μη αρνητικούς ακέραιους, χωρισμένους με κόμμα.');
    const r = solvePartition(a);
    let h = `<h3>Δεδομένα</h3><p>Α = {${a.join(', ')}} &nbsp;→&nbsp; άθροισμα = ${r.sum}</p>`;
    if (r.odd) return h + '<p class="bad">Το άθροισμα είναι περιττό, άρα δεν υπάρχει διαμέριση.</p>';
    h += `<p>Ημιάθροισμα <b>H = ${r.H}</b>. Ψάχνουμε υποσύνολο με άθροισμα H.</p><h3>Σύνολα B(i)</h3>`;
    for (const s of r.steps) h += `<p><b>aᵢ = ${s.ai}</b> → B(${s.i}) = <span class="chips">{${s.cur.map(v => `<span class="${s.fresh.includes(v) ? 'new' : ''}">${v}</span>`).join('')}}</span></p>`;
    h += '<p class="mut">Κίτρινα: νέα στοιχεία (το aᵢ και τα b+aᵢ ≤ H). Ο αλγόριθμος σταματά μόλις εμφανιστεί το H ή τελειώσουν οι αριθμοί.</p>';
    if (r.found < 0) return h + `<p class="bad">Το ${r.H} δεν εμφανίστηκε σε κανένα B(i), άρα <b>δεν υπάρχει διαμέριση</b>.</p>`;
    h += `<p class="ok">Στο B(${r.found}) εμφανίστηκε το ${r.H}.</p><h3>Ανάκτηση της διαμέρισης</h3><p>Πηγαίνουμε προς τα πίσω: πώς προέκυψε το H;</p>`;
    const lines = r.chain.map(c => c.rest === 0 ? `${c.v} = ${c.ai} &nbsp;(στο B(${c.level}))` : `${c.v} = ${c.ai} + ${c.rest} &nbsp;(στο B(${c.level}))`);
    const sum = x => x.reduce((p, q) => p + q, 0);
    return h + `<pre>${lines.join('\n')}</pre><p><b>Διαμέριση:</b> {${r.part1.join(', ')}} – {${r.part2.join(', ')}} &nbsp;(αθροίσματα ${sum(r.part1)} και ${sum(r.part2)})</p><p class="mut">Πολυπλοκότητα O(n·H): εδώ έγιναν ${r.ops} πράξεις. Δεν είναι πολυωνυμικός ως προς το μέγεθος της εισόδου (το H είναι εκθετικό ως προς το πλήθος των ψηφίων).</p>`;
  });
}
function partRand() { const n = 6 + Math.floor(Math.random() * 3); const a = []; for (let i = 0; i < n; i++) a.push(2 + Math.floor(Math.random() * 24)); if (a.reduce((x, y) => x + y, 0) % 2) a[0]++; $('#partIn').value = a.join(', '); partRun() }

/* ===================== ΑΝΑΓΩΓΕΣ ===================== */
function redShow(){show('redOut',()=>{const r12=$('#rd12').checked,r21=$('#rd21').checked;
  const Q=[['β1','Η L₁ είναι αποφασίσιμη','1d','2'],['β2','Η L₁ είναι μη αποφασίσιμη','1u','2'],['β3','Η L₂ είναι αποφασίσιμη','2d','1'],['β4','Η L₂ είναι μη αποφασίσιμη','2u','1']];
  let h=`<h3>${r12&&r21?'Με τ: L₁→L₂ και τ′: L₂→L₁':r12?'Με αναγωγή τ: L₁ → L₂':r21?'Με αναγωγή τ′: L₂ → L₁':'Χωρίς καμία αναγωγή'}</h3><table><tr><th></th><th>Γνωρίζουμε ότι…</th><th>Συμπέρασμα για την</th><th>Απάντηση</th></tr>`;
  for(const [id,txt,fact,lang] of Q)h+=`<tr><td>${id}</td><td class="l">${txt}</td><td>L${lang==='1'?'₁':'₂'}</td><td class="l">${redText(r12,r21,fact,lang)}</td></tr>`;
  return h+`</table><p class="mut">Κανόνας: αναγωγή L₁→L₂ σημαίνει «αν λύσω την L₂, λύνω και την L₁». Άρα η δυσκολία μεταφέρεται <b>προς την L₂</b> και η ευκολία <b>προς την L₁</b>.</p>`})}
function redConclude(){show('redOut2',()=>{const r12=$('#rd12').checked,r21=$('#rd21').checked,fact=$('#rdFact').value;
  return `<p>Αν ${FACT[fact]}:</p><ul><li>για την L₁: ${redText(r12,r21,fact,'1')}</li><li>για την L₂: ${redText(r12,r21,fact,'2')}</li></ul>`})}

/* ===================== ΚΑΡΤΕΣ ===================== */
let qOrder=[],qIdx=0,qShown=false,qKnown=new Set(JSON.parse(localStorage.getItem('thKnown')||'[]'));
function qSave(){localStorage.setItem('thKnown',JSON.stringify([...qKnown]))}
function qBuild(){qOrder=CARDS.map((_,i)=>i).filter(i=>!$('#qOnlyUnk').checked||!qKnown.has(i));qIdx=0;qShown=false;qRender()}
function qShuffle(){qBuild();for(let i=qOrder.length-1;i>0;i--){const j=Math.floor(Math.random()*(i+1));[qOrder[i],qOrder[j]]=[qOrder[j],qOrder[i]]}qRender()}
function qReset(){qKnown.clear();qSave();qBuild()}
function qRender(){
  $('#qStat').textContent=`Ξέρεις ${qKnown.size} από ${CARDS.length}`;
  if(!qOrder.length||qIdx>=qOrder.length){$('#qCard').innerHTML=qOrder.length?'<b>Τέλος σειράς.</b> Πάτα «Ανακάτεμα» για νέο γύρο.':'<b>Μπράβο!</b> Τα ξέρεις όλα.';$('#qBtns').innerHTML='';return}
  const c=CARDS[qOrder[qIdx]];
  $('#qCard').innerHTML=`<div class="mut">${qIdx+1} / ${qOrder.length}</div><p><b>${esc(c[0])}</b></p>${qShown?`<hr style="border:0;border-top:1px dashed var(--line)"><p>${esc(c[1])}</p>`:''}`;
  $('#qBtns').innerHTML=qShown?`<button class="b" data-action="qKnow">Το ήξερα ✓</button><button class="b s" data-action="qUnknow">Να το ξαναδώ ✗</button>`:`<button class="b" data-action="qShow">Δείξε την απάντηση</button>`;
}
function qMark(k){const id=qOrder[qIdx];k?qKnown.add(id):qKnown.delete(id);qSave();qIdx++;qShown=false;qRender()}

function qShow() { qShown = true; qRender() }
function qKnow() { qMark(true) }
function qUnknow() { qMark(false) }

/* ===================== ΕΚΚΙΝΗΣΗ ===================== */
const ACTIONS = { autDraw, autToDFA, autComplement, autMin, autWords, autRun, runNext, runPrev, runAll, runReset, reNFA, reDFA, reMin, reWords, reTest, reEquiv, reVsAut, cfgTest, cfgEnum, cfgToPDA, pdaRun, pumpAuto, pumpManual, tmRun, partRun, partRand, redShow, redConclude, qShuffle, qReset, qShow, qKnow, qUnknow };
document.addEventListener('click', e => { const b = e.target.closest('[data-action]'); if (!b || !ACTIONS[b.dataset.action]) return;
  const g = b.closest('.modes'); if (g) { g.querySelectorAll('button').forEach(x => x.classList.remove('act')); b.classList.add('act') }
  if (REDRAW.has(b.dataset.action)) lastDraw = b.dataset.action;
  ACTIONS[b.dataset.action]() });
const REDRAW = new Set(['autDraw','autToDFA','autComplement','autMin','reNFA','reDFA','reMin']); let lastDraw = null;
$('#hideDead').addEventListener('change', () => { if (lastDraw) ACTIONS[lastDraw]() });
$('#qOnlyUnk').addEventListener('change', qBuild);

function loadAutPreset(p) { $('#autText').value = p.text; if (p.sigma) $('#sigma').value = p.sigma; $('#autOut').innerHTML = '' }
fillSelect($('#autPreset'), AUT_PRESETS, loadAutPreset); loadAutPreset(AUT_PRESETS[3]); $('#autPreset').value = 3;
$('#rePreset').innerHTML = RE_PRESETS.map((x, i) => `<option value="${i}">${esc(x[0])}</option>`).join('');
$('#rePreset').onchange = () => { const p = RE_PRESETS[$('#rePreset').value]; $('#reText').value = p[1]; $('#sigma').value = p[2]; $('#reOut').innerHTML = '' };
$('#reText').value = RE_PRESETS[0][1];
fillSelect($('#cfgPreset'), CFG_PRESETS, p => { $('#cfgText').value = p.text; $('#cfgWord').value = p.w; $('#cfgOut').innerHTML = '' });
$('#cfgText').value = CFG_PRESETS[0].text; $('#cfgWord').value = CFG_PRESETS[0].w;
fillSelect($('#pdaPreset'), PDA_PRESETS, p => { $('#pdaText').value = p.text; $('#pdaWord').value = p.w; $('#cfgOut').innerHTML = '' });
$('#pdaText').value = PDA_PRESETS[0].text; $('#pdaWord').value = PDA_PRESETS[0].w;
fillSelect($('#tmPreset'), TM_PRESETS, p => { $('#tmText').value = p.text; $('#tmInput').value = p.input; $('#tmConv').value = p.conv; $('#tmOut').innerHTML = '' });
$('#tmText').value = TM_PRESETS[0].text; $('#tmInput').value = TM_PRESETS[0].input; $('#tmConv').value = TM_PRESETS[0].conv;
$('#pmLang').innerHTML = LANGS.map((l, i) => `<option value="${i}">${esc(l.name)}</option>`).join('');
$('#partIn').value = '3, 1, 4, 1, 5, 9, 2, 6, 5';
redShow();
const tabs = $('#tabs');
$$('.panel').forEach((p, i) => {
  const b = document.createElement('button'); b.textContent = p.dataset.title;
  b.onclick = () => { $$('.panel').forEach(x => x.classList.remove('on')); $$('#tabs button').forEach(x => x.classList.remove('on')); p.classList.add('on'); b.classList.add('on'); location.hash = p.id };
  tabs.appendChild(b); if (i === 0) { p.classList.add('on'); b.classList.add('on') }
});
const hh = location.hash.slice(1); if (hh) { const i = $$('.panel').findIndex(p => p.id === hh); if (i >= 0) $$('#tabs button')[i].click() }
qBuild();
