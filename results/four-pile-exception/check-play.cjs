'use strict';
// Run the offline engine and the controls with a minimal DOM. No browser or network.
const fs=require('node:fs'), path=require('node:path'), vm=require('node:vm');
const assert=require('node:assert/strict');
const body=fs.readFileSync(path.join(__dirname,'play.html'),'utf8');
function element(){
  return {children:[],attrs:{},value:'',textContent:'',disabled:false,
    setAttribute(k,v){this.attrs[k]=v;},appendChild(t){this.children.push(t);},focus(){}};
}
const ids=Object.fromEntries(Array.from(body.matchAll(/id="(\w+)"/g),m=>[m[1],element()]));
const document={getElementById(id){assert.ok(ids[id],id);return ids[id];},createElement:element};
const js=body.match(/<script>([\s\S]+)<\/script>/)[1];
const api=vm.runInNewContext(js+'\n;({score,first,second,maskOf,act,left,winning,reply,table,state:()=>({x,b,mask,done}),buttons,chart})',{document});
const {score,first,second,maskOf,act,left,winning,reply,table,state,buttons,chart}=api;
const click=id=>{assert.ok(!ids[id].disabled,id+' disabled');ids[id].onclick();};
const labels=[
  [15,0,14,13,10,8,3,12,2,4,11,1,7,9,5,6],
  [15,1,11,2,7,10,8,3,14,13,9,5,4,0,6,12]
];
assert.equal(table.length,8744256);
assert.equal(ids.grid.children.length,4);
assert.equal(ids.bars.children.length,15);
assert.equal(state().b,7);
assert.ok(ids.take.disabled);
let games=0,replies=0;
for(let t=0;t<2;t++){
  click(t?'eight':'seven');
  const board=t?second:first;
  for(let m=0;m<16;m++)assert.equal(score(left(board,m)),labels[t][m]);
  for(let b=0;b<=20;b++){
    const w=winning(board,b,true);
    assert.equal(w.length,b===15?0:1);
    if(b<15){
      const mask=labels[t].indexOf(b);
      assert.equal(w[0][0],mask);
      chart[b].onclick();
      assert.equal(state().b,b);
      assert.equal(state().x[0],board[0]);
      for(let i=0;i<4;i++)if(mask>>i&1)buttons[i].onclick();
      click('check');assert.match(ids.tip.textContent,/That wins/);
      click('take');click('undo');assert.equal(state().mask,mask);
      click('clear');assert.equal(state().mask,0);
    }
    for(let n=1;n<=15+b;n++){
      const m=n<=15?n:0,p=m?0:n-15;
      const y=left(board,m),k=b-p,r=reply(y,k);
      assert.ok(act(y,k,...r));
      assert.equal(score(left(y,r[0]))===k-r[1],score(y)!==k);
      replies++;
    }
    ids.stake.value=String(b);click('go');
    click('hint');click('count');
    let plies=0;
    while(!state().done){
      assert.ok(++plies<260);
      const {x,b}=state();
      const [m,p]=reply(x,b);
      if(p){ids.amount.value=String(p);click('pay');}
      else {
        for(let j=0;j<4;j++)if(m>>j&1)buttons[j].onclick();
        click('take');
      }
    }
    assert.match(ids.status.textContent,b===15?/I win/:/You win/);
    click('reset');assert.equal(state().b,b);games++;
  }
}
ids.stake.value='-1';click('go');assert.equal(state().b,20);
ids.amount.value='9999';click('pay');assert.equal(state().b,20);
ids.stake.value='999';click('go');click('hint');assert.match(ids.tip.textContent,/984 bank coins/);
console.log(table.length+' states, both corners, '+replies+' replies, '+games+' complete games and all presets passed.');
