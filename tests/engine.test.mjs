import { test } from 'node:test';
import assert from 'node:assert/strict';
import { createRequire } from 'node:module';

const require = createRequire(import.meta.url);
const T = require('../src/engine.js');
const B = ['0', '1'];

/* ---------- Αυτόματα ---------- */
const endsIn01 = 'start q0\nfinal q2\nq0 0,1 q0\nq0 0 q1\nq1 1 q2';

test('ΜΠΑ → ΑΠΑ για «τελειώνει σε 01» δίνει 3 καταστάσεις', () => {
  const { D } = T.toDFA(T.parseAut(endsIn01), B);
  assert.equal(D.states.size, 3);
  assert.ok(T.simulate(D, [...'1101']).acc);
  assert.ok(!T.simulate(D, [...'0110']).acc);
});

test('ε-μεταβάσεις: a*b*', () => {
  const A = T.parseAut('start p\nfinal q\np a p\np ε q\nq b q');
  assert.ok(T.simulate(A, [...'aab']).acc);
  assert.ok(T.simulate(A, []).acc);
  assert.ok(!T.simulate(A, [...'ba']).acc);
});

test('συμπλήρωμα εναλλάσσει την αποδοχή', () => {
  const A = T.parseAut(endsIn01), C = T.complementAut(A, B);
  for (const w of ['', '0', '01', '101', '10']) assert.notEqual(T.simulate(A, [...w]).acc, T.simulate(C, [...w]).acc, w);
});

test('ελαχιστοποίηση: (1+011)* έχει 4 καταστάσεις (με την παγίδα)', () => {
  const { N } = T.compileRegex('(1+011)*', B);
  assert.equal(T.minimizeAut(N, B).states.size, 4);
});

test('λέξεις της (1+011)* κατά μήκος', () => {
  const { N } = T.compileRegex('(1+011)*', B);
  assert.deepEqual(T.enumWords(N, B, 6, 6), ['', '1', '11', '011', '111', '0111']);
});

test('ισοδυναμία: ΜΠΑ ⇔ regex «2ο = προτελευταίο γράμμα, μήκος ≥ 4»', () => {
  const nfa = T.parseAut('start s\nfinal f\ns 0,1 a\na 0 b0\na 1 b1\nb0 0,1 b0\nb1 0,1 b1\nb0 0 c0\nb1 1 c1\nc0 0,1 f\nc1 0,1 f');
  const re = T.compileRegex('Σ0Σ*0Σ+Σ1Σ*1Σ', B).N;
  assert.ok(T.equivalentAut(re, nfa, B).eq);
  const half = T.compileRegex('Σ0Σ*0Σ', B).N;
  const r = T.equivalentAut(half, nfa, B);
  assert.equal(r.eq, false);
  assert.ok(typeof r.word === 'string');
});

test('regex χωρίς την υπολέξη 111 ≡ αντίστοιχο ΑΠΑ', () => {
  const re = T.compileRegex('0*+0*(1+11)(00*(1+11))*0*', B).N;
  const dfa = T.parseAut('start a\nfinal a b c\na 0 a\na 1 b\nb 0 a\nb 1 c\nc 0 a');
  assert.ok(T.equivalentAut(re, dfa, B).eq);
});

test('regex: σφάλματα σύνταξης', () => {
  assert.throws(() => T.parseRegex('(ab', ['a', 'b']));
  assert.throws(() => T.parseRegex('*a', ['a']));
  assert.throws(() => T.parseRegex('Σa', []));
});

/* ---------- Γραμματικές / PDA ---------- */
test('Earley: aⁿbⁿ και ίσα a,b', () => {
  const G = T.parseCFG('S -> aSb | ε');
  assert.ok(T.earley(G, 'aabb') && T.earley(G, '') && !T.earley(G, 'aab'));
  const E = T.parseCFG('S -> aSbS | bSaS | ε');
  assert.ok(T.earley(E, 'abba') && !T.earley(E, 'aab'));
});

test('αριστερότερη παραγωγή για διφορούμενη γραμματική', () => {
  const G = T.parseCFG('E -> (E) | E+E | E*E | x | y');
  const d = T.deriveLeftmost(G, 'x+x*y');
  assert.ok(d && d[d.length - 1].f.join('') === 'x+x*y');
});

test('απαρίθμηση γλώσσας', () => {
  assert.deepEqual(T.enumLanguage(T.parseCFG('S -> aSb | ε'), 4), ['', 'ab', 'aabb']);
});

test('PDA wwᴿ: δέχεται abba, απορρίπτει abb', () => {
  const P = T.parsePDA('start s\nfinal f\ns a ε -> s a\ns b ε -> s b\ns ε ε -> f ε\nf a a -> f ε\nf b b -> f ε');
  assert.ok(T.runPDA(P, 'abba').accepted);
  assert.ok(!T.runPDA(P, 'abb').accepted);
});

test('γραμματική → PDA δέχεται την ίδια γλώσσα', () => {
  const G = T.parseCFG('S -> aSa | bSb | c');
  const P = T.parsePDA(T.grammarToPDAText(G));
  assert.ok(T.runPDA(P, 'abcba').accepted);
  assert.ok(!T.runPDA(P, 'abcab').accepted);
});

/* ---------- Θεώρημα άντλησης ---------- */
const lang = prefix => T.LANGS.find(l => l.name.startsWith(prefix));

test('άντληση CFL: για {aⁿbⁿcⁿ} δεν επιβιώνει κανένας διαχωρισμός', () => {
  const L = lang('{aⁿbⁿcⁿ'), w = L.w(3);
  assert.equal(T.pumpSearch(L, w, 'cfl', 3, false).survCount, 0);
});

test('άντληση CFL: η {aⁿb²ⁿ} (που είναι CFL) έχει επιβιώνοντες διαχωρισμούς', () => {
  const L = lang('{aⁿb²ⁿ'), w = L.w(3);
  assert.ok(T.pumpSearch(L, w, 'cfl', 3, false).survCount > 0);
});

test('άντληση κανονικών: {aⁿbⁿ} και {aᵖ : p πρώτος} δεν αντλούνται', () => {
  for (const [p, n] of [['{aⁿbⁿ :', 3], ['{aᵖ', 5]]) {
    const L = lang(p), w = L.w(n);
    assert.equal(T.pumpSearch(L, w, 'reg', n, false).survCount, 0, p);
  }
});

/* ---------- Turing ---------- */
test('TM: σβήσιμο, αντιμετάθεση a↔b, διαδοχή', () => {
  const run = (txt, inp, conv) => T.runTM(T.parseTM(txt), inp, conv, 500);
  assert.equal(run('start s\ns a -> q #\nq # -> s R\ns # -> h #', 'aaa', 'left').result, '');
  assert.equal(run('start q0\nq0 # -> q1 L\nq1 a -> q2 b\nq2 b -> q1 L\nq1 b -> q3 a\nq3 a -> q1 L\nq1 # -> h #', 'abab', 'slides').result, 'baba');
  assert.equal(run('start q0\nq0 # -> h I', 'III', 'slides').result, 'IIII');
});

test('TM: κρέμασμα και όριο βημάτων', () => {
  assert.equal(T.runTM(T.parseTM('start s\ns a -> s R'), 'a', 'left', 50).status, 'stuck');
  assert.equal(T.runTM(T.parseTM('start s\ns # -> s R\ns a -> s R'), 'a', 'left', 20).status, 'limit');
  assert.equal(T.runTM(T.parseTM('start s\ns a -> s L'), 'a', 'left', 20).status, 'left');
});

/* ---------- Διαμέριση ---------- */
test('διαμέριση: βρίσκει λύση και ανακτά τα υποσύνολα', () => {
  const r = T.solvePartition([10, 7, 8, 15, 2, 12, 11, 25]);
  assert.equal(r.H, 45);
  const s = x => x.reduce((p, q) => p + q, 0);
  assert.equal(s(r.part1), 45); assert.equal(s(r.part2), 45);
  assert.deepEqual([...r.part1, ...r.part2].sort((a, b) => a - b), [2, 7, 8, 10, 11, 12, 15, 25]);
});

test('διαμέριση: περιττό άθροισμα και στιγμιότυπο χωρίς λύση', () => {
  assert.equal(T.solvePartition([1, 2, 4]).odd, true);
  assert.equal(T.solvePartition([2, 2, 6]).found, -1);
});

/* ---------- Αναγωγές ---------- */
test('αναγωγή L₁→L₂: ποια συμπεράσματα βγαίνουν', () => {
  assert.match(T.redText(true, false, '1u', '2'), /μη αποφασίσιμη/);
  assert.match(T.redText(true, false, '2d', '1'), /αποφασίσιμη/);
  assert.match(T.redText(true, false, '1d', '2'), /κανένα/);
  assert.match(T.redText(true, false, '2u', '1'), /κανένα/);
});

test('αμφίδρομη αναγωγή: και τα τέσσερα συμπεράσματα βγαίνουν', () => {
  assert.match(T.redText(true, true, '1d', '2'), /αποφασίσιμη/);
  assert.match(T.redText(true, true, '2u', '1'), /μη αποφασίσιμη/);
});
