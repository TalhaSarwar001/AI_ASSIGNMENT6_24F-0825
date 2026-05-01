
/* ================================================================
   WUMPUS WORLD – Knowledge-Based Agent
   Propositional Logic KB + CNF + Resolution Refutation
================================================================ */

// ── Globals ──────────────────────────────────────────────────────
let ROWS, COLS, grid, agent, kb, metrics, autoTimer, episodeOver;

// ── DOM refs ─────────────────────────────────────────────────────
const $ = id => document.getElementById(id);
const btnInit  = $('btn-init');
const btnStep  = $('btn-step');
const btnAuto  = $('btn-auto');
const btnStop  = $('btn-stop');
const btnRestart = $('btn-restart');

btnInit.onclick    = initEpisode;
btnStep.onclick    = () => stepAgent();
btnAuto.onclick    = startAuto;
btnStop.onclick    = stopAuto;
btnRestart.onclick = () => { $('overlay').style.display='none'; initEpisode(); };
$('btn-kb-toggle').onclick = toggleKB;

// ================================================================
//  KNOWLEDGE BASE
// ================================================================
class KnowledgeBase {
  constructor() {
    this.clauses   = [];   // CNF: array of Sets of literals (strings)
    this.sentences = [];   // human-readable
    this.stepCount = 0;
  }

  // Add a raw CNF clause (Set of literal strings)
  addClause(clause, label='') {
    const key = [...clause].sort().join('|');
    if (!this.clauses.some(c => [...c].sort().join('|') === key)) {
      this.clauses.push(clause);
      this.sentences.push({ clause, label });
    }
  }

  // TELL: biconditional B_r,c <=> P_adj1 v P_adj2 ...
  // Encodes both directions as CNF clauses
  tellBreeze(r, c, adjacents) {
    const bLit = `B_${r}_${c}`;
    const pLits = adjacents.map(([ar,ac]) => `P_${ar}_${ac}`);
    if (pLits.length === 0) return;
    // B => (P1 v P2 v ...): {¬B, P1, P2, ...}
    this.addClause(new Set([`¬${bLit}`, ...pLits]), `B${r}${c}⇒(${pLits.join('∨')})`);
    // Each Pi => B: {¬Pi, B}
    for (const p of pLits) {
      this.addClause(new Set([`¬${p}`, bLit]), `${p}⇒B${r}${c}`);
    }
    metrics.kbClauses = this.clauses.length;
  }

  tellStench(r, c, adjacents) {
    const sLit = `S_${r}_${c}`;
    const wLits = adjacents.map(([ar,ac]) => `W_${ar}_${ac}`);
    if (wLits.length === 0) return;
    this.addClause(new Set([`¬${sLit}`, ...wLits]), `S${r}${c}⇒(${wLits.join('∨')})`);
    for (const w of wLits) {
      this.addClause(new Set([`¬${w}`, sLit]), `${w}⇒S${r}${c}`);
    }
    metrics.kbClauses = this.clauses.length;
  }

  // TELL percept facts
  tellFact(lit, label='') {
    this.addClause(new Set([lit]), label || lit);
    metrics.kbClauses = this.clauses.length;
  }

  // ── Resolution Refutation ───────────────────────────────────
  // Returns {proved, steps, trace}
  // To prove α: add ¬α, derive empty clause ⊥
  ask(query) {
    const negQuery = negateLit(query);
    const workingClauses = this.clauses.map(c => new Set(c));
    workingClauses.push(new Set([negQuery]));

    const trace = [];
    let steps = 0;
    let changed = true;

    trace.push({ type:'query', text:`Prove: ${query}  →  Add negation: {${negQuery}}` });

    while (changed) {
      changed = false;
      const n = workingClauses.length;
      for (let i = 0; i < n && steps < 400; i++) {
        for (let j = i + 1; j < n && steps < 400; j++) {
          const resolvent = resolve(workingClauses[i], workingClauses[j]);
          if (resolvent === null) continue;
          steps++;
          this.stepCount++;
          metrics.inferenceSteps = this.stepCount;

          if (resolvent.size === 0) {
            trace.push({ type:'contra', text:`Step ${steps}: ⊥ (empty clause) — CONTRADICTION FOUND` });
            trace.push({ type:'success', text:`∴ ${query} is PROVED SAFE ✓` });
            return { proved: true, steps, trace };
          }
          const rKey = [...resolvent].sort().join('|');
          if (!workingClauses.some(c => [...c].sort().join('|') === rKey)) {
            workingClauses.push(resolvent);
            changed = true;
            if (trace.length < 30) {
              trace.push({
                type:'step',
                text:`Step ${steps}: {${[...workingClauses[i]].join(',')}} ⊗ {${[...workingClauses[j]].join(',')}} → {${[...resolvent].join(',')}}`
              });
            }
          }
        }
      }
    }
    trace.push({ type:'fail', text:`No contradiction found — ${query} is UNKNOWN` });
    return { proved: false, steps, trace };
  }
}

// resolve two clauses on exactly ONE complementary literal pair.
// Returns the resolvent Set, or null if:
//   - no complementary pair exists
//   - more than one complementary pair (binary resolution requires exactly one)
//   - the resolvent is a tautology
function resolve(c1, c2) {
  let pivot = null;
  for (const lit of c1) {
    if (c2.has(negateLit(lit))) {
      if (pivot !== null) return null; // multiple pivots => not a valid binary resolvent
      pivot = lit;
    }
  }
  if (pivot === null) return null; // no complementary pair
  const resolvent = new Set([...c1, ...c2]);
  resolvent.delete(pivot);
  resolvent.delete(negateLit(pivot));
  // Tautology check: if resolvent contains both L and ¬L, discard
  for (const l of resolvent) {
    if (resolvent.has(negateLit(l))) return null;
  }
  return resolvent;
}

function negateLit(lit) {
  return lit.startsWith('¬') ? lit.slice(1) : `¬${lit}`;
}

// ================================================================
//  ENVIRONMENT
// ================================================================
function initEpisode() {
  ROWS = Math.max(3, Math.min(8, parseInt($('inp-rows').value) || 4));
  COLS = Math.max(3, Math.min(8, parseInt($('inp-cols').value) || 4));
  const numPits = Math.max(1, Math.min(6, parseInt($('inp-pits').value) || 3));
  episodeOver = false;
  stopAuto();

  metrics = { inferenceSteps:0, kbClauses:0, safeCells:0, visitedCells:0, unknownCells:0, dangerCells:0 };

  // Build grid cells
  grid = [];
  for (let r = 0; r < ROWS; r++) {
    grid[r] = [];
    for (let c = 0; c < COLS; c++) {
      grid[r][c] = {
        hasPit: false, hasWumpus: false, hasGold: false,
        visited: false, safe: false, danger: false,
        percepts: { breeze: false, stench: false, glitter: false }
      };
    }
  }

  // Place pits (not at start 0,0)
  let placed = 0;
  while (placed < numPits) {
    const r = randInt(0, ROWS-1), c = randInt(0, COLS-1);
    if ((r === 0 && c === 0) || grid[r][c].hasPit) continue;
    grid[r][c].hasPit = true;
    placed++;
  }

  // Place Wumpus (not at start, not on pit)
  let wr, wc;
  do { wr = randInt(0, ROWS-1); wc = randInt(0, COLS-1); }
  while ((wr === 0 && wc === 0) || grid[wr][wc].hasPit);
  grid[wr][wc].hasWumpus = true;

  // Place Gold (not at start)
  let gr2, gc;
  do { gr2 = randInt(0, ROWS-1); gc = randInt(0, COLS-1); }
  while (gr2 === 0 && gc === 0);
  grid[gr2][gc].hasGold = true;

  // Compute percepts for all cells
  for (let r = 0; r < ROWS; r++) {
    for (let c = 0; c < COLS; c++) {
      for (const [nr,nc] of neighbors(r,c)) {
        if (grid[nr][nc].hasPit)    grid[r][c].percepts.breeze  = true;
        if (grid[nr][nc].hasWumpus) grid[r][c].percepts.stench  = true;
      }
      if (grid[r][c].hasGold) grid[r][c].percepts.glitter = true;
    }
  }

  // Init agent
  agent = { r:0, c:0, score:0, alive:true, wumpusKilled:false, hasArrow:true, hasGold:false };
  grid[0][0].visited = true;
  grid[0][0].safe    = true;

  kb = new KnowledgeBase();
  kb.tellFact('¬P_0_0', 'Start cell has no pit');
  kb.tellFact('¬W_0_0', 'Start cell has no wumpus');

  // Clear logs
  $('log-box').innerHTML     = '';
  $('res-scroll').innerHTML  = '';
  $('kb-scroll').innerHTML   = '';

  log('info', `Episode started — ${ROWS}×${COLS} grid, ${numPits} pits`);
  log('info', `Agent spawns at (0,0)`);

  // Perceive start cell
  perceiveAndTell();
  updateMetrics();
  renderGrid();

  btnStep.disabled = false;
  btnAuto.disabled = false;
  btnStop.disabled = true;
}

// ================================================================
//  PERCEPT + TELL
// ================================================================
function perceiveAndTell() {
  const {r,c} = agent;
  const cell   = grid[r][c];
  const adj    = neighbors(r,c);

  // Update chips
  activateChip('chip-breeze',  cell.percepts.breeze,  false);
  activateChip('chip-stench',  cell.percepts.stench,  true);
  activateChip('chip-glitter', cell.percepts.glitter, false, true);
  activateChip('chip-bump',    false, false);
  activateChip('chip-scream',  agent.wumpusKilled, false);

  // TELL KB facts for this cell
  if (cell.percepts.breeze) {
    kb.tellFact(`B_${r}_${c}`, `Breeze at (${r},${c})`);
    kb.tellBreeze(r, c, adj);
    log('warn', `Breeze detected at (${r},${c})`);
  } else {
    kb.tellFact(`¬B_${r}_${c}`, `No breeze at (${r},${c})`);
    // No breeze ⟹ no pit in any adjacent cell
    for (const [nr,nc] of adj) {
      kb.tellFact(`¬P_${nr}_${nc}`, `No breeze@(${r},${c})⟹¬Pit@(${nr},${nc})`);
    }
    log('ok', `No breeze at (${r},${c}) — adjacent cells pit-free`);
  }

  if (cell.percepts.stench) {
    kb.tellFact(`S_${r}_${c}`, `Stench at (${r},${c})`);
    kb.tellStench(r, c, adj);
    log('warn', `Stench detected at (${r},${c})`);
  } else {
    kb.tellFact(`¬S_${r}_${c}`, `No stench at (${r},${c})`);
    for (const [nr,nc] of adj) {
      kb.tellFact(`¬W_${nr}_${nc}`, `No stench@(${r},${c})⟹¬Wumpus@(${nr},${nc})`);
    }
    log('ok', `No stench at (${r},${c}) — adjacent cells wumpus-free`);
  }

  if (cell.percepts.glitter && !agent.hasGold) {
    agent.hasGold = true;
    agent.score  += 1000;
    log('ok', `✨ Gold grabbed! Score +1000`);
    kb.tellFact(`Gold_grabbed`, 'Gold collected');
  }

  // Mark this cell safe & visited in KB
  kb.tellFact(`¬P_${r}_${c}`, `Visited ⟹ no pit at (${r},${c})`);
  kb.tellFact(`¬W_${r}_${c}`, `Visited ⟹ no wumpus at (${r},${c})`);
  grid[r][c].safe    = true;
  grid[r][c].danger  = false;

  renderKB();
}

// ================================================================
//  AGENT STEP
// ================================================================
function stepAgent() {
  if (episodeOver) return;
  const {r,c} = agent;
  const frontier = neighbors(r,c).filter(([nr,nc]) => !grid[nr][nc].visited);

  if (frontier.length === 0) {
    // Backtrack: BFS over visited cells to find one adjacent to an unvisited safe cell
    log('info', 'No frontier from current cell — backtracking to find safe unvisited cells');
    const target = findUnvisitedReachable();
    if (!target) {
      // As a last resort, look for ANY unvisited cell reachable via visited path
      const anyTarget = findAnyUnvisitedViaBFS();
      if (!anyTarget) { endEpisode('win', 'All reachable cells explored!'); return; }
      log('warn', `Last resort: moving to unknown (${anyTarget[0]},${anyTarget[1]})`);
      moveTo(...anyTarget);
      return;
    }
    moveTo(...target);
    return;
  }

  // ── ASK KB for each frontier cell ──
  clearResTrace();
  let moved = false;

  // First pass: find a provably safe frontier cell
  for (const [nr,nc] of frontier) {
    const rPit    = kb.ask(`¬P_${nr}_${nc}`);
    const rWumpus = kb.ask(`¬W_${nr}_${nc}`);
    renderResTrace(nr, nc, rPit, rWumpus);

    if (rPit.proved && rWumpus.proved) {
      log('ok', `✅ (${nr},${nc}) proved SAFE — moving`);
      grid[nr][nc].safe = true;
      moveTo(nr, nc);
      moved = true;
      break;
    }
  }

  if (!moved) {
    // No cell proved safe — choose frontier cell not already tried
    // Prefer cells not marked dangerous
    const candidate = frontier.find(([nr,nc]) => !grid[nr][nc].danger) || frontier[0];
    log('warn', `No frontier cell proved safe — risking (${candidate[0]},${candidate[1]})`);
    moveTo(...candidate);
  }
}

function moveTo(nr, nc) {
  agent.score--;
  agent.r = nr; agent.c = nc;
  grid[nr][nc].visited = true;
  $('agent-pos').textContent = `(${nr},${nc})`;
  $('score-val').textContent  = agent.score;
  log('info', `Moved to (${nr},${nc})`);

  // Check death
  if (grid[nr][nc].hasPit) {
    agent.alive = false;
    agent.score -= 1000;
    endEpisode('pit', `Agent fell into a pit at (${nr},${nc})!`);
    return;
  }
  if (grid[nr][nc].hasWumpus && !agent.wumpusKilled) {
    agent.alive = false;
    agent.score -= 1000;
    endEpisode('wumpus', `Agent was eaten by the Wumpus at (${nr},${nc})!`);
    return;
  }

  perceiveAndTell();
  updateMetrics();
  renderGrid();
}

// BFS to find an unvisited SAFE cell reachable through visited cells
function findUnvisitedReachable() {
  const seen = new Set();
  const queue = [[agent.r, agent.c]];
  while (queue.length) {
    const [r,c] = queue.shift();
    const key = `${r},${c}`;
    if (seen.has(key)) continue;
    seen.add(key);
    for (const [nr,nc] of neighbors(r,c)) {
      if (!grid[nr][nc].visited && grid[nr][nc].safe) return [nr,nc];
      if (grid[nr][nc].visited) queue.push([nr,nc]);
    }
  }
  return null;
}

// BFS to find ANY unvisited cell reachable through visited cells (fallback)
function findAnyUnvisitedViaBFS() {
  const seen = new Set();
  const queue = [[agent.r, agent.c]];
  while (queue.length) {
    const [r,c] = queue.shift();
    const key = `${r},${c}`;
    if (seen.has(key)) continue;
    seen.add(key);
    for (const [nr,nc] of neighbors(r,c)) {
      if (!grid[nr][nc].visited) return [nr,nc];
      queue.push([nr,nc]);
    }
  }
  return null;
}

// ================================================================
//  AUTO RUN
// ================================================================
function startAuto() {
  if (episodeOver) return;
  const delay = Math.max(100, parseInt($('inp-delay').value) || 600);
  btnAuto.disabled = true;
  btnStep.disabled = true;
  btnStop.disabled = false;
  autoTimer = setInterval(() => {
    if (episodeOver) { stopAuto(); return; }
    stepAgent();
  }, delay);
}

function stopAuto() {
  clearInterval(autoTimer);
  autoTimer = null;
  if (!episodeOver) {
    btnAuto.disabled = false;
    btnStep.disabled = false;
  }
  btnStop.disabled = true;
}

// ================================================================
//  END EPISODE
// ================================================================
function endEpisode(reason, msg) {
  episodeOver = true;
  stopAuto();
  btnStep.disabled = true;
  btnAuto.disabled = true;

  const icons = { pit:'💀', wumpus:'👹', win:'🏆' };
  const titles = { pit:'Agent Died', wumpus:'Wumpus Wins', win:'Episode Complete' };

  $('overlay-icon').textContent  = icons[reason]  || '💀';
  $('overlay-title').textContent = titles[reason] || 'Game Over';
  $('overlay-msg').textContent   = msg;
  $('overlay-stats').innerHTML   =
    `Score: <strong>${agent.score}</strong><br>` +
    `Inference Steps: <strong>${metrics.inferenceSteps}</strong><br>` +
    `KB Clauses: <strong>${metrics.kbClauses}</strong><br>` +
    `Cells Visited: <strong>${metrics.visitedCells}</strong>`;
  $('overlay').style.display = 'flex';

  // Reveal entire grid
  revealGrid();
  renderGrid();
  log(reason === 'win' ? 'ok' : 'err', msg);
}

function revealGrid() {
  for (let r = 0; r < ROWS; r++)
    for (let c = 0; c < COLS; c++) {
      if (grid[r][c].hasPit || grid[r][c].hasWumpus) grid[r][c].danger = true;
    }
}

// ================================================================
//  RENDER GRID
// ================================================================
function renderGrid() {
  const wrap = $('grid-wrap');
  let html = `<div class="wumpus-grid" style="grid-template-columns:repeat(${COLS},auto)">`;

  for (let r = ROWS-1; r >= 0; r--) {
    for (let c = 0; c < COLS; c++) {
      const cell  = grid[r][c];
      const isAgent = agent.r === r && agent.c === c;
      const isFrontier = !cell.visited && neighbors(agent.r, agent.c).some(([nr,nc]) => nr===r && nc===c);
      let cls = 'cell ';
      if (isAgent)        cls += 'agent';
      else if (cell.danger)   cls += 'danger';
      else if (cell.safe && cell.visited) cls += 'visited safe';
      else if (cell.safe)     cls += 'safe';
      else if (isFrontier)    cls += 'frontier';
      else                    cls += 'unknown';

      let icons = '';
      if (isAgent) icons += '🤖';
      if (cell.hasGold && !agent.hasGold) icons += '✨';
      if (episodeOver) {
        if (cell.hasPit)    icons += '🕳️';
        if (cell.hasWumpus) icons += '👹';
      }

      const proofLabel = (cell.safe && !cell.visited) ? '<span class="cell-proof">✓safe</span>' : '';
      const danger2    = (cell.danger && episodeOver) ? '<span class="cell-label">' + (cell.hasPit ? 'Pit':'Wumpus') + '</span>' : '';
      const breezeHint = (cell.visited && cell.percepts.breeze) ? '<span class="cell-prob">💨</span>' : '';
      const stenchHint = (cell.visited && cell.percepts.stench) ? '<span class="cell-proof" style="color:#ff6b35">🦨</span>' : '';

      html += `<div class="${cls}" title="(${r},${c})">
        <span class="cell-coords">${r},${c}</span>
        <span class="cell-icons">${icons}</span>
        ${danger2}
        ${proofLabel}
        ${breezeHint}${stenchHint}
      </div>`;
    }
  }
  html += '</div>';
  wrap.innerHTML = html;
  $('agent-pos').textContent = `(${agent.r},${agent.c})`;
  $('score-val').textContent  = agent.score;
}

// ================================================================
//  RENDER KB
// ================================================================
function renderKB() {
  const box = $('kb-scroll');
  if (!kb || kb.sentences.length === 0) {
    box.innerHTML = '<p class="kb-empty">No clauses yet.</p>';
    return;
  }
  let html = '';
  for (const {clause, label} of kb.sentences) {
    const lits = [...clause].join(' ∨ ');
    const typ  = label.includes('safe') ? 'safe' : label.includes('axiom') ? 'axiom' : '';
    html += `<div><span class="clause-tag ${typ}">{${lits}}</span><span style="color:#4a5080;font-size:.62rem"> — ${label}</span></div>`;
  }
  box.innerHTML = html;
  box.scrollTop = box.scrollHeight;
}

// ================================================================
//  RESOLUTION TRACE RENDER
// ================================================================
let resTraceHTML = '';
function clearResTrace() { resTraceHTML = ''; }
function logRes(type, text) { resTraceHTML += `<div class="res-entry res-${type}">${escHtml(text)}</div>`; }

function renderResTrace(nr, nc, rPit, rWumpus) {
  let html = `<div class="res-entry res-query">──── Query: (${nr},${nc}) ────</div>`;

  html += `<div class="res-entry res-query">¬P_${nr}_${nc} ?</div>`;
  for (const t of rPit.trace) {
    html += `<div class="res-entry res-${t.type}">${escHtml(t.text)}</div>`;
  }

  html += `<div class="res-entry res-query">¬W_${nr}_${nc} ?</div>`;
  for (const t of rWumpus.trace) {
    html += `<div class="res-entry res-${t.type}">${escHtml(t.text)}</div>`;
  }

  const box = $('res-scroll');
  box.innerHTML = html;
  box.scrollTop = box.scrollHeight;
}

// ================================================================
//  METRICS + LOG
// ================================================================
function updateMetrics() {
  let safe=0, visited=0, unknown=0, danger=0;
  for (let r=0;r<ROWS;r++) for(let c=0;c<COLS;c++) {
    const cell = grid[r][c];
    if (cell.visited) visited++;
    if (cell.safe && !cell.visited) safe++;
    if (cell.danger) danger++;
    if (!cell.visited && !cell.safe) unknown++;
  }
  metrics.safeCells    = safe;
  metrics.visitedCells = visited;
  metrics.unknownCells = unknown;
  metrics.dangerCells  = danger;

  $('m-steps').textContent   = metrics.inferenceSteps;
  $('m-clauses').textContent = metrics.kbClauses;
  $('m-safe').textContent    = metrics.safeCells;
  $('m-visited').textContent = metrics.visitedCells;
  $('m-unknown').textContent = metrics.unknownCells;
  $('m-danger').textContent  = metrics.dangerCells;
}

function log(type, msg) {
  const box = $('log-box');
  const el  = document.createElement('div');
  el.className = `log-entry log-${type}`;
  el.textContent = `[${timestamp()}] ${msg}`;
  box.appendChild(el);
  box.scrollTop = box.scrollHeight;
}

// ================================================================
//  UTILITIES
// ================================================================
function neighbors(r,c) {
  return [[r-1,c],[r+1,c],[r,c-1],[r,c+1]]
    .filter(([nr,nc]) => nr>=0 && nr<ROWS && nc>=0 && nc<COLS);
}

function randInt(min, max) {
  return Math.floor(Math.random() * (max - min + 1)) + min;
}

function timestamp() {
  return new Date().toLocaleTimeString('en-GB', {hour12:false});
}

function escHtml(str) {
  return str.replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;');
}

function activateChip(id, active, isStench=false, isGlitter=false) {
  const el = $(id);
  el.classList.toggle('active',    active);
  el.classList.toggle('stench',   active && isStench);
  el.classList.toggle('glitter',  active && isGlitter);
}

function toggleKB() {
  const box = $('kb-scroll');
  const btn = $('btn-kb-toggle');
  const hidden = box.style.display === 'none';
  box.style.display = hidden ? '' : 'none';
  btn.textContent   = hidden ? 'Hide' : 'Show';
}
