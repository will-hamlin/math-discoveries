// Run with Node.js. Test game choices, then simulate the controls without a browser.
const fs=require('node:fs'), vm=require('node:vm'), assert=require('node:assert/strict');
const html=fs.readFileSync(require('node:path').join(__dirname,'play.html'),'utf8');
const code=html.split('<script>')[1].split('</script>')[0];
class Element {
  constructor(){this.style={};this.options=[];this.items=[];this.value='';}
  append(e){this.items.push(e);}
  add(e){if(!this.options.length)this.value=e.value;this.options.push(e);}
  setAttribute(k,v){this[k]=v;}
  replaceChildren(){this.options=[];this.value='';}
  click(){assert.ok(!this.disabled);this.onclick();}
}
const tags=new Map([...html.matchAll(/ id="([^"]+)"/g)].map(m=>[m[1],new Element()]));
tags.get('start').value='7';
const document={getElementById:k=>tags.get(k),createElement:()=>new Element(),createElementNS:()=>new Element()};
const Option=class{constructor(s,v){this.value=v;}};
const context=vm.createContext({document,Option,assert,console});
vm.runInContext(code+`
assert.equal(value(0),8);
assert.equal(scores.size,538);
assert.deepEqual([...letters].map((_,i)=>value(1<<i)),[5,1,4,0,0,6,0,0,2,0,3,2,7,1,1,1]);
assert.equal(nodes.length,16);
assert.equal(el('lines').items.length,15);
let cases=0;
for(const [mask,v] of scores)for(let n=0;n<=8;n++){
  const b=bestMove(mask,n),r=reply(mask,n);
  assert.equal(b===null,v===n);
  if(!r){assert.equal(mask,full);assert.equal(n,0);continue;}
  const [m,c]=r;
  assert.ok(m?legal(mask,m)&&c===0:c>0&&c<=n);
  assert.equal(value(mask|m)===n-c,v!==n);
  cases++;
}
for(const n of [6,7,8]){
  el('start').value=String(n);el('start').onchange();
  assert.equal(pile,n);assert.equal(marked,0);
  el('hint').click();assert.equal(tip,n===6?32:n===7?4096:0);
  if(n===8){el('take').value='8';el('remove').click();assert.equal(pile,0);continue;}
  let count=0;
  while(!done){
    assert.ok(++count<26);
    const [m,c]=bestMove(marked,pile);
    if(c){el('take').value=String(c);el('remove').click();}
    else {
      for(let i=0;i<16;i++)if(m>>i&1)nodes[i].click();
      assert.equal(pick,m);el('mark').click();
    }
  }
  assert.ok(message.includes('You won'));
}
el('reset').click();
nodes[1].click();nodes[2].click();assert.equal(pick,4);
el('clear').click();assert.equal(pick,0);
console.log(cases+' nonterminal positions and the controls passed.');
`,context);
