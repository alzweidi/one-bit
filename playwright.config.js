const {defineConfig} = require('@playwright/test');
const baseURL = 'http://127.0.0.1:43781';
module.exports = defineConfig({
  testDir: './tests',
  testMatch: 'ui.spec.js',
  projects: [{name: 'chromium', use: {browserName: 'chromium'}}],
  workers: 1, retries: 0, timeout: 30000,
  reporter: [['line'], ['json', {outputFile:'build/playwright.json'}]],
  use: {baseURL, viewport:{width:1280,height:930}},
  webServer: {command:'python3 demo/server.py --port 43781', url:baseURL, reuseExistingServer:false}
});
