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
const api=vm.runInNewContext(js+'\n;({score,full,maskOf,act,left,winning,reply,pascal,table,state:()=>({x,b,mask,done}),buttons,chart})',{document});
const {score,full,maskOf,act,left,winning,reply,pascal,table,state,buttons,chart}=api;
assert.equal(table.length,94710);
assert.equal(score(full),79);
const same=(x,y)=>assert.deepEqual(JSON.parse(JSON.stringify(x)),y);
function choose(n,k){
  if(k>n||k<0)return 0;
  let r=1;
  for(let i=1;i<=k;i++)r=r*(n-i+1)/i;
  return r;
}
for(let k=0;k<=90;k++){
  const replies=winning(full,k,true);
  const n=k<79?choose(9,Math.floor(k/8)):Number(k>79);
  assert.equal(replies.length,n);
  assert.equal(new Set(replies.map(r=>r.join())).size,n);
  assert.equal(Number(pascal(9n,3n,BigInt(k))),n);
  for(const [m,t] of replies){
    assert.ok(act(full,k,m,t));
    assert.equal(score(left(full,m)),k-t);
    if(k===7)assert.equal(m,1023);
    if(k===8)assert.ok((m>>9)===5 && ((~m)&511).toString(2).replaceAll('0','').length===1);
  }
}
// Verify the table by the original game rules on all smaller positions.
// Enumerate the number of selected singletons, independent of the prefix masks.
let tested=0,edges=0;
const seen=new Uint32Array(81);
for(let z=0;z<=40;z++)for(let y=0;y<=20;y++)for(let x=0;x<=10;x++){
  for(let r=0;r<=9;r++){
    const i=z*2310+y*110+x*10+r;
    for(let dx=0;dx<=Math.min(x,1);dx++)for(let dy=0;dy<=Math.min(y,1);dy++)
      for(let dz=0;dz<=Math.min(z,1);dz++)for(let ds=0;ds<=r;ds++){
        if(dx+dy+dz+ds===0)continue;
        const v=table[i-dx*10-dy*110-dz*2310-ds];
        seen[v]=i+1;edges++;
      }
    let v=0;while(seen[v]===i+1)v++;
    assert.equal(table[i],v);
    const p=Array.from({length:9},(_,i)=>Number(i<r)).concat(x,y,z);
    assert.equal(score(p),v);
    tested++;
  }
}
// Every distinct labeled opening followed by a legal optimal reply when possible.
let plies=0;
for(const stake of [7,8,39,79,80]){
  for(let first=1;first<=4095+stake;first++){
    const m=first<=4095?first:0, amount=m?0:first-4095;
    const y=left(full,m), b=stake-amount, r=reply(y,b);
    assert.ok(act(y,b,...r));
    assert.equal(score(left(y,r[0]))===b-r[1],score(y)!==b);
    plies++;
  }
}
const click=id=>{assert.ok(!ids[id].disabled,id+' disabled');ids[id].onclick();};
assert.equal(ids.grid.children.length,12);assert.equal(ids.bars.children.length,10);
assert.equal(state().b,7);assert.ok(ids.take.disabled);
for(let i=0;i<10;i++)buttons[i].onclick();
click('check');assert.match(ids.tip.textContent,/That wins/);click('take');
click('undo');assert.equal(state().mask,1023);assert.equal(state().b,7);
click('clear');assert.equal(state().mask,0);
click('eight');click('count');assert.match(ids.tip.textContent,/^9 /);
for(let i=1;i<10;i++)buttons[i].onclick();
buttons[11].onclick();click('check');assert.match(ids.tip.textContent,/That wins/);
click('take');click('reset');assert.equal(state().b,8);
ids.amount.value='-2';click('pay');assert.equal(state().b,8);
ids.amount.value='1';click('pay');click('undo');assert.equal(state().b,8);
chart[4].onclick();assert.equal(state().b,32);click('count');assert.match(ids.tip.textContent,/^126 /);
ids.stake.value='79';click('go');click('hint');assert.match(ids.tip.textContent,/no winning/);
ids.stake.value='80';click('go');click('hint');assert.match(ids.tip.textContent,/1 bank coin/);
ids.stake.value='0';click('go');assert.ok(ids.pay.disabled);
ids.stake.value='1000';click('go');assert.equal(state().b,0);
ids.singles.value='9';ids.extra.value='3';ids.custom.value='8';click('calc');assert.match(ids.calcOutput.textContent,/9\./);
ids.singles.value='1000';ids.extra.value='1000';ids.custom.value=String(500n<<1000n);click('calc');
assert.equal(ids.calcOutput.textContent.replace(/\D/g,'').length,300);
ids.singles.value='1001';click('calc');assert.match(ids.calcOutput.textContent,/Use 0/);
let complete=0;
for(const k of [0,1,7,8,15,39,78,79,80,999]){
  ids.stake.value=String(k);click('go');
  let moves=0;
  while(!state().done){
    const {x,b}=state();assert.ok(++moves<=80);
    const [m,p]=reply(x,b);
    if(p){ids.amount.value=String(p);click('pay');}
    else {
      for(let i=0;i<12;i++)if(m&(1<<i))buttons[i].onclick();
      click('take');
    }
  }
  assert.match(ids.status.textContent,k===79?/I win/:/You win/);complete++;
}
console.log(tested+' values, '+edges+' options, '+plies+' replies and '+complete+' complete games passed.');
console.log('All opening counts through 90, move validation, hints, undo, presets, chart and large numbers passed.');
