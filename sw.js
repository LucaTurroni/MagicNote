// La versione si cambia in version.js, non qui.
importScripts('version.js');
const V='magicnote-'+self.VERSION;
const R=['A','2','3','4','5','6','7','8','9','10','J','Q','K'];
const CORE=['./','index.html','version.js','manifest.webmanifest'];
const EXTRA=['logo-192.png','logo-512.png','logo-maskable-512.png','heic2any.min.js','tiff.js',...['penna','patrick-hand','indie-flower','dancing-script','permanent-marker','special-elite'].map(f=>f+'.woff2'),...['H','D','C','S'].flatMap(s=>R.map(r=>`${r}${s}.webp`))];
// 'no-cache' chiede sempre al server se il file è cambiato: niente copie vecchie.
const PACKS=['disegni.json','home.json','icone.json'];   // file creati dall'app e caricati a mano
const req=f=>new Request(f,{cache:'no-cache'});
// Un'immagine mancante non blocca più installazione e aggiornamenti.
self.addEventListener('install',e=>e.waitUntil(caches.open(V).then(async c=>{
  await c.addAll(CORE.map(req));await Promise.allSettled([...EXTRA,...PACKS].map(f=>c.add(req(f))));await self.skipWaiting()})));
// Disegni e Home: risponde subito con la copia salvata e intanto cerca il file nuovo, che vale dal prossimo avvio.
async function pack(e,PACK){
  const c=await caches.open(V),old=await c.match(PACK);
  const net=fetch(req(PACK)).then(async r=>{if(r.ok)await c.put(PACK,r.clone());else if(r.status===404)await c.delete(PACK);return r});
  if(old){e.waitUntil(net.catch(()=>{}));return old}
  return net.catch(()=>new Response('',{status:404}));
}
self.addEventListener('activate',e=>e.waitUntil(caches.keys()
  .then(k=>Promise.all(k.filter(x=>/^magicnote-/.test(x)&&x!==V).map(x=>caches.delete(x)))).then(()=>self.clients.claim())));
self.addEventListener('fetch',e=>{if(e.request.method==='GET')
  e.respondWith(PACKS.includes(new URL(e.request.url).pathname.split('/').pop())?pack(e,new URL(e.request.url).pathname.split('/').pop()):caches.open(V).then(c=>c.match(e.request,{ignoreSearch:true})).then(r=>r||fetch(e.request)))});
