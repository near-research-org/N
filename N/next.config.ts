const basePath = '/hilbert-problems'

export default {
  basePath,
  output: 'export',
  distDir: 'out' + basePath,
  trailingSlash: true,
  env: { NEXT_PUBLIC_BASE_PATH: basePath },
}
