// Check both the engine and the turn controls without an external package.
'use strict';
const fs = require('node:fs');
const vm = require('node:vm');
const assert = require('node:assert/strict');
const source = fs.readFileSync(__dirname + '/play.html','utf8');
const blocks = [...source.matchAll(/<script[^>]*>([\s\S]*?)<\/script>/g)];
assert.equal(blocks.length,2);

function button(){
  return {
    attrs:{},children:[],disabled:false,
    append(child){this.children.push(child);},
    focus(){},
    setAttribute(k,v){this.attrs[k]=v;},
    click(){if(!this.disabled)this.onclick();}
  };
}
const nodes = Object.fromEntries([...source.matchAll(/ id="([\w-]+)"/g)].map(m=>[m[1],button()]));
nodes.n.value="1";
const document = {
  getElementById:id=>nodes[id],
  createElement:t=>{assert.equal(t,'button');return button();}
};
const game = vm.createContext({document,assert});
for(const block of blocks) vm.runInContext(block[1],game);
vm.runInContext(`
assert.equal(piles.length,6);
for(let n=0;n<=3;n++){
  const board=start(n);
  assert.equal(loses(board),n===0);
  assert.equal(moves(board).length,20);
  assert.equal(new Set(moves(board).map(m=>after(board,m).sort((a,b)=>a-b).join(','))).size,n?10:4);
  assert.equal(winners(board).map(nameOf).join(','),n?'BDE,CDE':'');
  for(const m of moves(board)) {
    const good=winners(board).map(nameOf).includes(nameOf(m));
    const next=turn(board,m);
    assert(!next.end);
    assert.equal(loses(next.x),!good);
  }
  el("n").value=String(n);
  el("n").onchange();
  for(const i of [1,3,4]) piles[i].click();
  assert.equal(el("play").disabled,false);
  assert.equal(piles[0].disabled,true);
  piles[3].click();
  assert(el("play").disabled);
  piles[3].click();
  el("play").click();
  assert.equal(x.reduce((s,t)=>s+t),board.reduce((s,t)=>s+t)-6);
  el("undo").click();
  assert.equal(x.join(','),board.join(','));
  assert(el("undo").disabled);
  for(let count=0;!ended;count++){
    assert(count<12);
    el("hint").click();
    if(!selected.length) {
      assert.equal(n,0);
      for(const i of moves(x)[0])piles[i].click();
    }
    assert(!el("play").disabled);
    el("play").click();
  }
  assert(el("message").textContent.includes(n?"You win":"I win"));
  assert(el("hint").disabled);
  assert(el("play").disabled);
  el("reset").click();
  assert(!ended);
  assert.equal(x.join(','),board.join(','));
}
`,game);
console.log('Four boards, all 80 openings, perfect replies, hint, undo, restart and end states passed.');
