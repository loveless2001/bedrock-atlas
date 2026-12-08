const { chromium } = require("playwright-core");
const fs = require("fs"), path = require("path");
const page_url = process.argv[2], out = process.argv[3];
const S = { width: 1280, height: 720 };
(async () => {
  const b = await chromium.launch({ channel: "chrome", headless: true });
  const ctx = await b.newContext({ viewport: S, recordVideo: { dir: path.join(__dirname, "vid"), size: S } });
  await ctx.addInitScript(() => {
    try { localStorage.setItem("bdgd-lang", "en"); } catch (e) {}
    addEventListener("DOMContentLoaded", () => {
      const c = document.createElement("div");
      c.style.cssText = "position:fixed;left:0;top:0;width:22px;height:22px;margin:-11px 0 0 -11px;border-radius:50%;border:2px solid #fff;background:rgba(255,255,255,.25);box-shadow:0 0 12px rgba(255,255,255,.6);z-index:99999;pointer-events:none;transition:transform .12s,background .12s;translate:640px 600px";
      document.body.appendChild(c);
      addEventListener("mousemove", e => { c.style.translate = e.clientX + "px " + e.clientY + "px"; }, true);
      addEventListener("mousedown", () => { c.style.transform = "scale(.6)"; c.style.background = "rgba(255,255,255,.8)"; }, true);
      addEventListener("mouseup", () => { c.style.transform = ""; c.style.background = "rgba(255,255,255,.25)"; }, true);
    });
  });
  const t0 = Date.now();
  const p = await ctx.newPage();
  const log = [];
  p.on("pageerror", e => log.push("ERR " + e.message));
  await p.goto(page_url);
  await p.waitForTimeout(400);
  const T = () => ((Date.now() - t0) / 1000).toFixed(1);
  let mx = 640, my = 600;
  async function go(sel, wait = 0) {
    const el = p.locator(sel).first();
    await el.scrollIntoViewIfNeeded();
    await p.waitForTimeout(60);
    const r = await el.boundingBox();
    const x = r.x + r.width / 2, y = r.y + r.height / 2, n = 14;
    for (let i = 1; i <= n; i++) { const e = i / n, k = e * e * (3 - 2 * e); await p.mouse.move(mx + (x - mx) * k, my + (y - my) * k); await p.waitForTimeout(16); }
    mx = x; my = y;
    await p.waitForTimeout(130);
    await p.mouse.down(); await p.waitForTimeout(90); await p.mouse.up();
    log.push(T() + " " + sel);
    await p.waitForTimeout(wait);
  }
  await p.waitForTimeout(2200);
  await go("#pick-obs", 1800);
  await go(".thing", 2300);
  await go("#next", 1700);
  await go("#to-over", 1000);
  await go("#o-swap", 400);
  await go("#map .node[data-id=cut]", 900);
  await go("#c-pull", 1900);
  await go("#c-x", 400);
  await go("#o-restart", 600);
  await go("#pick-god", 1700);
  await go(".thing", 3000);
  log.push(T() + " endcard");
  await p.evaluate(() => {
    const f = getComputedStyle(document.querySelector("#intro h1")).fontFamily, m = getComputedStyle(document.querySelector("#where")).fontFamily;
    const d = document.createElement("div");
    d.style.cssText = "position:fixed;inset:0;z-index:99998;display:grid;place-content:center;text-align:center;background:rgba(6,9,14,.72);opacity:0;transition:opacity 1.1s";
    d.style.background = "rgba(6,9,14,.88)";
    const mk = (txt, css, fam) => { const e = document.createElement("div"); e.innerHTML = txt; e.style.cssText = css; e.style.fontFamily = fam; d.appendChild(e); };
    mk("FIVE LAYERS · 43 ASSUMPTIONS · TWO WAYS IN", "font-size:14px;font-weight:500;letter-spacing:.24em;color:#8fa0b8;margin-bottom:26px", m);
    mk('The map of <span style="color:#f07ab4">assumptions</span>', "font-size:84px;font-weight:700;line-height:1.05;color:#eef2f8;letter-spacing:-.02em", f);
    mk("What does everything we know stand on?", "font-size:22px;color:#c9d3e2;margin-top:30px", f);
    [...document.body.children].forEach(c => { if (c.style.zIndex == "99999") c.style.opacity = 0; });
    document.body.appendChild(d);
    requestAnimationFrame(() => requestAnimationFrame(() => d.style.opacity = 1));
  });
  await p.waitForTimeout(3600);
  log.push(T() + " end");
  const v = p.video();
  await ctx.close();
  fs.copyFileSync(await v.path(), out);
  await b.close();
  console.log(log.join("\n"));
})();
