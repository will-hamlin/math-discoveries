// Run the embedded calculator and instrumented controls without a browser.
const fs = require('node:fs');
const vm = require('node:vm');
const assert = require('node:assert/strict');
const html = fs.readFileSync(require('node:path').join(__dirname, 'play.html'), 'utf8');
const code = html.split('<script>')[1].split('</script>')[0];

class Element {
  constructor() { this.value = ''; }
  setAttribute(k, v) { this[k] = v; }
  click() { assert.ok(!this.disabled); this.onclick(); }
}
const tags = new Map([...html.matchAll(/ id="([^"]+)"/g)].map(m => [m[1], new Element()]));
const document = {getElementById: k => tags.get(k)};
const context = vm.createContext({document, console, assert});
vm.runInContext(code + `
const direct = new Map();
for(let a=0;a<=30;a++)for(let b=0;b<=30;b++)for(let c=0;c<=30;c++){
  const used=new Set();
  for(let p=Math.max(0,a-1);p<=a;p++)for(let q=Math.max(0,b-1);q<=b;q++)
    for(let r=Math.max(0,c-1);r<=c;r++)if(p+q+r<a+b+c)used.add(direct.get([p,q,r].join()));
  const board=[a,b,c].map(BigInt);
  let g=0;while(used.has(g))g++;
  assert.equal(value(board),g);
  direct.set(board.join(),g);
  for(let coin=0;coin<=8;coin++){
    const t=BigInt(coin);
    const r=reply(board,t);
    if(!r){assert.equal(a+b+c+coin,0);continue;}
    const [m,n]=r;
    assert.ok(m?legal(board,m)&&n===0n:n>0n&&n<=t);
    assert.equal(BigInt(direct.get(left(board,m).join()))===t-n,g!==coin);
  }
}
for(const p of [6,7,8]){
  el('v'+p).click();
  el('hint').click();
  assert.ok(el('tip').textContent.includes(p===6?'take 5':p===7?'no forced win':'from C'));
  for(let j=0;!done;j++){
    assert.ok(j<30);
    const [m,n]=reply(x,k);
    if(m){
      for(let i=0;i<3;i++)if(m>>i&1)el('abc'[i]).click();
      assert.equal(mask,m);el('take').click();
    }else{el('quantity').value=String(n);el('pay').click();}
  }
  assert.equal(note.includes('You win'),p!==7);
}
el('reset').click();el('quantity').value='0';el('pay').click();
assert.equal(k,6n);assert.ok(el('tip').textContent.includes('whole number'));
el('quantity').value='7';el('pay').click();assert.equal(k,6n);
const big=10n**100n;
for(const shift of [0n,1n,2n]){
  for(const [id,num] of [['na',big+1n],['nb',2n*big],['nc',3n*big+shift],['nk',6n]])
    el(id).value=String(num);
  el('start').click();
  assert.equal(value(x),[1,6,7][Number(shift)]);
}
el('na').value='1.2';el('start').click();assert.ok(el('inputNote').textContent.length>0);
for(const id of ['na','nb','nc','nk'])el(id).value='0';
el('start').click();assert.ok(done && el('take').disabled && el('pay').disabled);
console.log(direct.size+' triple labels, all replies with 0–8 coins, 101-digit and control tests passed.');
`,context);
