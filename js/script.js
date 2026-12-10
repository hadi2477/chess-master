// Chess Master: mesin aturan catur, antarmuka, dan bot minimax.
"use strict";

const $ = (id) => document.getElementById(id);
const boardEl = $("chessboard");
const files = "abcdefgh";
const glyphs = {
  w: { k:"♔", q:"♕", r:"♖", b:"♗", n:"♘", p:"♙" },
  b: { k:"♚", q:"♛", r:"♜", b:"♝", n:"♞", p:"♟" }
};
const values = { p:100, n:320, b:330, r:500, q:900, k:20000 };
let state, history = [], selected = null, selectedMoves = [], flipped = false;
let gameMode = "local", botDifficulty = "medium", pendingPromotion = null, botThinking = false;

function initialState() {
  const b = Array.from({length:8},()=>Array(8).fill(null));
  const back = ["r","n","b","q","k","b","n","r"];
  for(let c=0;c<8;c++){ b[0][c]={type:back[c],color:"b"}; b[1][c]={type:"p",color:"b"}; b[6][c]={type:"p",color:"w"}; b[7][c]={type:back[c],color:"w"}; }
  return { board:b, turn:"w", castling:{wk:true,wq:true,bk:true,bq:true}, enPassant:null, halfmove:0, fullmove:1, lastMove:null, status:"playing", check:false, moves:[] };
}
const clone = s => JSON.parse(JSON.stringify(s));
const inside = (r,c) => r>=0&&r<8&&c>=0&&c<8;
const opposite = color => color==="w"?"b":"w";
const squareName = ([r,c]) => files[c]+(8-r);
const same = (a,b) => a&&b&&a[0]===b[0]&&a[1]===b[1];

function findKing(s,color){
  for(let r=0;r<8;r++)for(let c=0;c<8;c++){const p=s.board[r][c];if(p&&p.color===color&&p.type==="k")return [r,c];}
  return null;
}
function isAttacked(s,r,c,by){
  const b=s.board;
  // Pion menyerang secara diagonal, berlawanan dengan arah geraknya.
  const pawnRow=r+(by==="w"?1:-1);
  for(const dc of [-1,1])if(inside(pawnRow,c+dc)&&b[pawnRow][c+dc]?.color===by&&b[pawnRow][c+dc].type==="p")return true;
  for(const [dr,dc] of [[-2,-1],[-2,1],[-1,-2],[-1,2],[1,-2],[1,2],[2,-1],[2,1]])
    if(inside(r+dr,c+dc)&&b[r+dr][c+dc]?.color===by&&b[r+dr][c+dc].type==="n")return true;
  for(const [dr,dc] of [[-1,-1],[-1,0],[-1,1],[0,-1],[0,1],[1,-1],[1,0],[1,1]])
    for(let step=1;step<8;step++){const rr=r+dr*step,cc=c+dc*step;if(!inside(rr,cc))break;const p=b[rr][cc];if(p){if(p.color===by&&(p.type==="k"&&step===1||p.type==="q"||((dr===0||dc===0)?p.type==="r":p.type==="b")))return true;break;}}
  return false;
}
function inCheck(s,color){const k=findKing(s,color);return k?isAttacked(s,k[0],k[1],opposite(color)):false;}

function pseudoMoves(s,r,c){
  const p=s.board[r][c];if(!p)return [];
  const out=[], color=p.color, enemy=opposite(color), b=s.board;
  const add=(rr,cc,extra={})=>{if(inside(rr,cc)&&(!b[rr][cc]||b[rr][cc].color!==color))out.push({from:[r,c],to:[rr,cc],...extra});};
  if(p.type==="p"){
    const dir=color==="w"?-1:1, start=color==="w"?6:1, last=color==="w"?0:7;
    if(inside(r+dir,c)&&!b[r+dir][c]){
      add(r+dir,c,{promotion:r+dir===last});
      if(r===start&&!b[r+2*dir][c])add(r+2*dir,c,{doublePawn:true});
    }
    for(const dc of [-1,1]){
      const rr=r+dir,cc=c+dc;
      if(inside(rr,cc)&&b[rr][cc]?.color===enemy)add(rr,cc,{promotion:rr===last});
      if(s.enPassant&&s.enPassant[0]===rr&&s.enPassant[1]===cc)add(rr,cc,{enPassant:true});
    }
  } else if(p.type==="n"){
    for(const [dr,dc] of [[-2,-1],[-2,1],[-1,-2],[-1,2],[1,-2],[1,2],[2,-1],[2,1]])add(r+dr,c+dc);
  } else if(p.type==="k"){
    for(let dr=-1;dr<=1;dr++)for(let dc=-1;dc<=1;dc++)if(dr||dc)add(r+dr,c+dc);
    const home=color==="w"?7:0, rights=s.castling;
    if(r===home&&c===4&&!inCheck(s,color)){
      const short=color==="w"?"wk":"bk",long=color==="w"?"wq":"bq";
      if(rights[short]&&!b[home][5]&&!b[home][6]&&b[home][7]?.type==="r"&&b[home][7]?.color===color&&!isAttacked(s,home,5,enemy)&&!isAttacked(s,home,6,enemy))
        out.push({from:[r,c],to:[home,6],castle:"k"});
      if(rights[long]&&!b[home][1]&&!b[home][2]&&!b[home][3]&&b[home][0]?.type==="r"&&b[home][0]?.color===color&&!isAttacked(s,home,3,enemy)&&!isAttacked(s,home,2,enemy))
        out.push({from:[r,c],to:[home,2],castle:"q"});
    }
  } else {
    const dirs=p.type==="b"?[[-1,-1],[-1,1],[1,-1],[1,1]]:p.type==="r"?[[-1,0],[1,0],[0,-1],[0,1]]:[[-1,-1],[-1,0],[-1,1],[0,-1],[0,1],[1,-1],[1,0],[1,1]];
    for(const [dr,dc] of dirs)for(let step=1;step<8;step++){const rr=r+dr*step,cc=c+dc*step;if(!inside(rr,cc))break;if(!b[rr][cc])out.push({from:[r,c],to:[rr,cc]});else{if(b[rr][cc].color!==color)out.push({from:[r,c],to:[rr,cc]});break;}}
  }
  return out;
}
function applyMove(s,m,promotionType="q"){
  const n=clone(s),[r,c]=m.from,[rr,cc]=m.to,p=n.board[r][c],captured=n.board[rr][cc];
  n.board[r][c]=null;
  if(m.enPassant)n.board[r+(p.color==="w"?1:-1)][cc]=null;
  if(m.castle){const row=r;if(m.castle==="k"){n.board[row][5]=n.board[row][7];n.board[row][7]=null;}else{n.board[row][3]=n.board[row][0];n.board[row][0]=null;}}
  n.board[rr][cc]={...p,type:m.promotion?promotionType:p.type};
  // Hak rokade hilang saat raja/benteng bergerak atau benteng sudut tertangkap.
  if(p.type==="k"){n.castling[p.color+"k"]=false;n.castling[p.color+"q"]=false;}
  if(p.type==="r"){
    if(r===7&&c===0)n.castling.wq=false;if(r===7&&c===7)n.castling.wk=false;
    if(r===0&&c===0)n.castling.bq=false;if(r===0&&c===7)n.castling.bk=false;
  }
  if(captured?.type==="r"){
    if(rr===7&&cc===0)n.castling.wq=false;if(rr===7&&cc===7)n.castling.wk=false;
    if(rr===0&&cc===0)n.castling.bq=false;if(rr===0&&cc===7)n.castling.bk=false;
  }
  n.enPassant=m.doublePawn?[(r+rr)/2,c]:null;
  n.halfmove=(p.type==="p"||captured||m.enPassant)?0:n.halfmove+1;
  if(s.turn==="b")n.fullmove++;
  n.turn=opposite(s.turn);n.lastMove={from:m.from,to:m.to};
  return {state:n,captured:captured||(m.enPassant?{type:"p",color:opposite(p.color)}:null),moving:p};
}
function legalMoves(s,color=s.turn){
  const all=[];
  for(let r=0;r<8;r++)for(let c=0;c<8;c++){const p=s.board[r][c];if(p?.color===color)for(const m of pseudoMoves(s,r,c)){const next=applyMove(s,m,m.promotion?"q":"q").state;if(!inCheck(next,color))all.push(m);}}
  return all;
}
function notation(s,m,moveResult,promotion){
  const p=moveResult.moving, capture=!!moveResult.captured||m.enPassant;
  if(m.castle)return m.castle==="k"?"O-O":"O-O-O";
  const pieceLetter={k:"K",q:"Q",r:"R",b:"B",n:"N",p:""}[p.type];
  let text=pieceLetter+(p.type==="p"&&capture?files[m.from[1]]:"")+(capture?"x":"")+squareName(m.to);
  if(m.promotion)text+="="+({q:"Q",r:"R",n:"N",b:"B"}[promotion||"q"]);
  const after=moveResult.state, check=inCheck(after,after.turn), replies=legalMoves(after);
  if(check)text+=replies.length?" +":" #";
  return text;
}

function render(){
  boardEl.innerHTML="";
  const checkKing=inCheck(state,state.turn)?findKing(state,state.turn):null;
  const legalForSelection=selectedMoves;
  for(let vr=0;vr<8;vr++)for(let vc=0;vc<8;vc++){
    const r=flipped?7-vr:vr,c=flipped?7-vc:vc,p=state.board[r][c];
    const sq=document.createElement("button");sq.type="button";sq.className="square "+((r+c)%2===0?"light":"dark");
    sq.setAttribute("role","gridcell");sq.setAttribute("aria-label",`${files[c]}${8-r}${p?" "+p.color+" "+p.type:""}`);
    if(selected&&same(selected,[r,c]))sq.classList.add("selected");
    if(state.lastMove&&(same(state.lastMove.from,[r,c])||same(state.lastMove.to,[r,c])))sq.classList.add("last-move");
    if(checkKing&&same(checkKing,[r,c]))sq.classList.add("in-check");
    const lm=legalForSelection.find(m=>same(m.to,[r,c]));if(lm)sq.classList.add(p?"capture":"legal");
    if(p){const span=document.createElement("span");span.className="piece "+(p.color==="w"?"white":"black");span.textContent=glyphs[p.color][p.type];sq.appendChild(span);}
    if(vc===0){const rank=document.createElement("span");rank.className="coord rank";rank.textContent=8-r;sq.appendChild(rank);}
    if(vr===7){const file=document.createElement("span");file.className="coord file";file.textContent=files[c];sq.appendChild(file);}
    sq.addEventListener("click",()=>onSquareClick(r,c));boardEl.appendChild(sq);
  }
  updatePanels();
}
function onSquareClick(r,c){
  if(state.status!=="playing"||botThinking||(gameMode==="bot"&&state.turn==="b"))return;
  const p=state.board[r][c];
  if(selected){
    const move=selectedMoves.find(m=>same(m.to,[r,c]));
    if(move){if(move.promotion){pendingPromotion=move;showPromotion(state.turn);}else commitMove(move);return;}
  }
  if(p&&p.color===state.turn){selected=[r,c];selectedMoves=legalMoves(state).filter(m=>same(m.from,selected));}
  else{selected=null;selectedMoves=[];}
  render();
}
function showPromotion(color){
  const dlg=$("promotionDialog"),choices=$("promotionChoices");choices.innerHTML="";
  for(const type of ["q","r","n","b"]){const btn=document.createElement("button");btn.textContent=glyphs[color][type];btn.title=({q:"Menteri",r:"Benteng",n:"Kuda",b:"Gajah"})[type];btn.addEventListener("click",()=>{dlg.close();commitMove(pendingPromotion,type);pendingPromotion=null;});choices.appendChild(btn);}
  dlg.showModal();
}
function commitMove(move,promotion="q"){
  const before=clone(state),result=applyMove(state,move,promotion),notationText=notation(state,move,result,promotion);
  history.push({before,move:clone(move),captured:result.captured,notation:notationText,color:state.turn});
  state=result.state;selected=null;selectedMoves=[];
  const replies=legalMoves(state),check=inCheck(state,state.turn);
  state.check=check;
  if(!replies.length)state.status=check?"checkmate":"stalemate";
  else if(state.halfmove>=100)state.status="draw";
  else state.status="playing";
  render();
  if(gameMode==="bot"&&state.turn==="b"&&state.status==="playing")setTimeout(makeBotMove,180);
}
function updatePanels(){
  const whiteTurn=state.turn==="w",isCheck=inCheck(state,state.turn);
  $("whiteTurn").classList.toggle("active",whiteTurn&&state.status==="playing");
  $("blackTurn").classList.toggle("active",!whiteTurn&&state.status==="playing");
  $("whiteTurn").textContent=whiteTurn&&state.status==="playing"?"Jalan":"Menunggu";
  $("blackTurn").textContent=!whiteTurn&&state.status==="playing"?"Jalan":"Menunggu";
  $("turnText").textContent=state.status==="playing"?(whiteTurn?"Putih sedang bermain":"Hitam sedang bermain"):"Permainan selesai";
  let title=whiteTurn?"Giliran Putih":"Giliran Hitam",desc="Pilih salah satu bidak untuk melihat langkah legal.";
  if(state.status==="checkmate"){title="Skakmat!";desc=(whiteTurn?"Hitam":"Putih")+" memenangkan permainan.";}
  else if(state.status==="stalemate"){title="Remis — Stalemate";desc="Tidak ada langkah legal, tetapi raja tidak sedang skak.";}
  else if(state.status==="draw"){title="Remis";desc="Aturan 50 langkah tanpa gerakan pion atau tangkapan.";}
  else if(isCheck){title="Skak!";desc="Raja "+(whiteTurn?"Putih":"Hitam")+" sedang terancam. Segera selamatkan raja.";}
  $("statusTitle").textContent=title;$("statusText").textContent=desc;
  const takenW=history.filter(h=>h.color==="w"&&h.captured).map(h=>glyphs.b[h.captured.type]).join(" ");
  const takenB=history.filter(h=>h.color==="b"&&h.captured).map(h=>glyphs.w[h.captured.type]).join(" ");
  $("whiteCaptured").textContent=takenW||"Belum ada bidak termakan";$("blackCaptured").textContent=takenB||"Belum ada bidak termakan";
  $("whiteTakes").textContent=takenW||"—";$("blackTakes").textContent=takenB||"—";
  $("moveCount").textContent=history.length+" langkah";
  const hist=$("moveHistory");hist.innerHTML="";
  if(!history.length)hist.innerHTML='<p class="empty">Belum ada langkah.</p>';
  for(let i=0;i<history.length;i+=2){
    const row=document.createElement("div");row.className="move-row";
    const no=document.createElement("span");no.className="move-no";no.textContent=(i/2+1)+".";
    const w=document.createElement("span");w.className="move-cell";w.textContent=history[i]?.notation||"";
    const b=document.createElement("span");b.className="move-cell";b.textContent=history[i+1]?.notation||"";
    row.append(no,w,b);hist.appendChild(row);
  }
  hist.scrollTop=hist.scrollHeight;
  $("difficultySelect").disabled=gameMode!=="bot";
}

function undo(){
  if(botThinking||!history.length)return;
  // Saat melawan bot, Undo mengembalikan satu giliran penuh (langkah bot + langkah pemain).
  let count=1;if(gameMode==="bot"&&state.turn==="w"&&history.length>=2)count=2;
  for(let i=0;i<count;i++){const h=history.pop();state=h.before;}
  selected=null;selectedMoves=[];render();
}
function newGame(){state=initialState();history=[];selected=null;selectedMoves=[];botThinking=false;render();}
function evaluate(s){
  let score=0;
  for(let r=0;r<8;r++)for(let c=0;c<8;c++){const p=s.board[r][c];if(!p)continue;
    const sign=p.color==="b"?1:-1;let positional=0;
    const center=3.5-(Math.abs(3.5-r)+Math.abs(3.5-c))/2;
    if(p.type==="p")positional=(p.color==="w"?6-r:r-1)*7+center*2;
    else if(p.type==="n"||p.type==="b")positional=center*9;
    else if(p.type==="q")positional=center*3;
    score+=sign*(values[p.type]+positional);
  }
  return score;
}
function orderedMoves(s,moves){
  return moves.map(m=>{const target=s.board[m.to[0]][m.to[1]],attacker=s.board[m.from[0]][m.from[1]];
    let score=target?10*values[target.type]-values[attacker.type]:0;
    if(m.promotion)score+=800;if(m.castle)score+=40;
    return {m,score};
  }).sort((a,b)=>b.score-a.score).map(x=>x.m);
}
function minimax(s,depth,alpha,beta,maximizing){
  const moves=legalMoves(s);
  if(!moves.length)return inCheck(s,s.turn)?(maximizing?-100000-depth:100000+depth):0;
  if(depth===0)return evaluate(s);
  const ordered=orderedMoves(s,moves);
  if(maximizing){
    let best=-Infinity;
    for(const m of ordered){const child=applyMove(s,m,"q").state;best=Math.max(best,minimax(child,depth-1,alpha,beta,false));alpha=Math.max(alpha,best);if(beta<=alpha)break;}
    return best;
  }else{
    let best=Infinity;
    for(const m of ordered){const child=applyMove(s,m,"q").state;best=Math.min(best,minimax(child,depth-1,alpha,beta,true));beta=Math.min(beta,best);if(beta<=alpha)break;}
    return best;
  }
}
function chooseBotMove(){
  const moves=orderedMoves(state,legalMoves(state));if(!moves.length)return null;
  const depth=botDifficulty==="easy"?1:botDifficulty==="medium"?2:3;
  let best=-Infinity,bestMoves=[];
  for(const m of moves){
    const child=applyMove(state,m,"q").state;
    const score=minimax(child,depth-1,-Infinity,Infinity,false);
    if(score>best){best=score;bestMoves=[m];}else if(score===best)bestMoves.push(m);
  }
  // Tingkat mudah sesekali memilih salah satu langkah legal agar permainan lebih santai.
  if(botDifficulty==="easy"&&Math.random()<0.35)return moves[Math.floor(Math.random()*moves.length)];
  return bestMoves[Math.floor(Math.random()*bestMoves.length)];
}
function makeBotMove(){
  if(state.status!=="playing"||state.turn!=="b")return;
  botThinking=true;$("statusTitle").textContent="Bot sedang berpikir…";$("statusText").textContent="Bot sedang mengevaluasi beberapa kemungkinan langkah.";
  setTimeout(()=>{
    const move=chooseBotMove();botThinking=false;if(move)commitMove(move);
  },30);
}
function setMode(){gameMode=$("modeSelect").value;botDifficulty=$("difficultySelect").value;newGame();}
$("modeSelect").addEventListener("change",setMode);
$("difficultySelect").addEventListener("change",()=>{botDifficulty=$("difficultySelect").value;});
$("newGameBtn").addEventListener("click",()=>$("newGameDialog").showModal());
$("cancelNewGame").addEventListener("click",()=>$("newGameDialog").close());
$("confirmNewGame").addEventListener("click",()=>{$("newGameDialog").close();newGame();});
$("undoBtn").addEventListener("click",undo);$("mobileUndo").addEventListener("click",undo);
function flip(){flipped=!flipped;render();}
$("flipBtn").addEventListener("click",flip);$("mobileFlip").addEventListener("click",flip);
newGame();
