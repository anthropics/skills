import { chromium } from 'playwright';

// Example: Discovering buttons and other elements on a page

const browser = await chromium.launch({ headless: true });
const page = await browser.newPage();

// Navigate to page and wait for it to fully load
await page.goto('http://localhost:5173');
await page.waitForLoadState('networkidle');

// Discover all buttons on the page
const buttons = await page.locator('button').all();
console.log(`Found ${buttons.length} buttons:`);
for (const [i, button] of buttons.entries()) {
  const text = (await button.isVisible()) ? await button.innerText() : '[hidden]';
  console.log(`  [${i}] ${text}`);
}

// Discover links
const links = await page.locator('a[href]').all();
console.log(`\nFound ${links.length} links:`);
for (const link of links.slice(0, 5)) { // Show first 5
  const text = (await link.innerText()).trim();
  const href = await link.getAttribute('href');
  console.log(`  - ${text} -> ${href}`);
}

// Discover input fields
const inputs = await page.locator('input, textarea, select').all();
console.log(`\nFound ${inputs.length} input fields:`);
for (const input of inputs) {
  const name = (await input.getAttribute('name')) || (await input.getAttribute('id')) || '[unnamed]';
  const inputType = (await input.getAttribute('type')) || 'text';
  console.log(`  - ${name} (${inputType})`);
}

// Take screenshot for visual reference
await page.screenshot({ path: '/tmp/page_discovery.png', fullPage: true });
console.log('\nScreenshot saved to /tmp/page_discovery.png');

await browser.close();
