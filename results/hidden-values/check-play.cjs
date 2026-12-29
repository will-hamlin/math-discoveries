// node check-play.cjs
// Exhaustively compare the shipped hint and opponent against direct normal play.
"use strict";
const fs = require("node:fs");
const path = require("node:path");
const vm = require("node:vm");
const assert = require("node:assert/strict");
const html = fs.readFileSync(path.join(__dirname,"play.html"),"utf8");
const engine = html.match(/<script id="rules">([\s\S]*?)<\/script>/)[1];
const makeGame = vm.runInNewContext(engine+"\nmakeGame");

function check(extra) {
  const G = makeGame(extra);
  const faces = 1023, full = (1<<19)-1;
  const letters = [0,1,3,6,12,24,48,extra ? 224 : 96,192,384];
  const win = new Uint8Array(1<<19);
  const seen = new Uint16Array(1024);
  for (let mask=1;mask<=faces;mask++) {
    for (let i=0;i<10;i++) if (mask>>i&1) seen[mask]|=letters[i];
  }
  let positions=0,moves=0;
  for (let p=full;p>=0;p--) {
    const known=seen[p&faces], visible=faces|(known<<10);
    if (p&~visible) continue;
    const ready=visible^p;
    let w=0;
    for (let m=ready;m;m=(m-1)&ready) {
      w |= 3 ^ win[p|m];
      moves++;
    }
    if (!(w&1)) w|=2;
    win[p]=w;
    for (let pile=0;pile<=1;pile++) {
      const s={ready,hidden:511^known,coin:Boolean(pile)};
      const turn=G.winning(s), reply=G.reply(s);
      assert.equal(turn!==null,Boolean(w&(1<<pile)));
      if (!ready && !pile) { assert.equal(reply,null); continue; }
      assert(G.legal(s,reply));
      if (turn!==null) assert.equal(reply,turn);
      const q=p|reply;
      const next=G.play(s,reply);
      const revealed=seen[q&faces];
      assert.equal(next.ready,(faces|(revealed<<10))^q);
      assert.equal(next.hidden,511^revealed);
      assert.equal(next.coin,Boolean(pile && reply));
      assert.equal(Boolean(win[q] & (1 << Number(next.coin))),turn===null);
    }
    positions++;
  }
  const best=[];
  for (let m=0;m<=faces;m++) {
    assert(G.legal(G.start,m));
    if (!(win[m]&(m ? 2 : 1))) best.push(m);
    const s=G.play(G.start,m);
    assert.equal(s.ready,(faces^m)|(seen[m]<<10));
    assert.equal(s.hidden,511^seen[m]);
    assert.equal(s.coin,m!==0);
  }
  assert.deepEqual(best,extra ? [] : [3]);
  assert(!G.legal(G.start,1<<10));
  assert(!G.legal(G.play(G.start,0),0));
  console.log(G.names[7],positions,"positions,",moves,"card moves, both coin states verified.");
}
check(false);
check(true);
