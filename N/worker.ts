// The static asset binding returns entire MP3s. Browsers also request byte
// ranges when scrubbing, resuming, or switching languages in mid-sentence.
type Bindings = { ASSETS: { fetch(request: Request): Promise<Response> } }

export default {
  async fetch(request: Request, {ASSETS}: Bindings) {
    const range = request.headers.get('Range')
    if (!range || request.method !== 'GET') return ASSETS.fetch(request)
    const match = /^bytes=(\d*)-(\d*)$/.exec(range)
    if (!match || !(match[1] || match[2])) return ASSETS.fetch(request)

    const source = await ASSETS.fetch(new Request(request.url))
    if (source.status !== 200) return source
    const audio = await source.arrayBuffer()
    const size = audio.byteLength
    const start = match[1] ? Number(match[1]) : Math.max(0,size-Number(match[2]))
    const end = match[1] && match[2] ? Math.min(size-1, Number(match[2])) : size-1
    if (start > end) {
      return new Response(null, {status:416, headers:{'Content-Range':'bytes */'+size}})
    }
    return new Response(audio.slice(start,end+1), {
      status:206,
      headers:{
        'Content-Type':'audio/mpeg',
        'Accept-Ranges':'bytes',
        'Content-Range':`bytes ${start}-${end}/${size}`,
        'Content-Length':String(end-start+1),
      },
    })
  },
}
