const {test, expect}=require('@playwright/test');

async function fit(page,width){
  await page.setViewportSize({width,height:900});
  const problems=await page.evaluate(()=>{
    const errors=[];
    if(document.documentElement.scrollWidth>innerWidth) errors.push('overflow');
    const controls=Array.from(document.querySelectorAll('button,input,summary,a')).filter(el=>el.offsetWidth);
    for(const el of controls){
      const a=el.getBoundingClientRect();
      if(a.x<-0.1||a.right>innerWidth+0.1) errors.push(el.outerHTML.slice(0,80));
      for(const other of controls){
        if(el===other) continue;
        const b=other.getBoundingClientRect();
        if(a.left<b.right&&b.left<a.right&&a.top<b.bottom&&b.top<a.bottom)
          errors.push('overlap '+el.id+' '+other.id);
      }
    }
    return errors;
  });
  expect(problems,'width '+width).toEqual([]);
}

test('live solve, edit and resize during replay',async({page})=>{
  await page.goto('/');
  await expect(page.locator('#verdict')).toHaveText('✓ Verified');
  await expect(page.locator('#ratio')).toContainText('× as many');
  await page.screenshot({path:'build/solver.png',fullPage:true});
  const metrics=await page.locator('.metrics').boundingBox();
  await page.screenshot({path:'build/replay.png',clip:{
    x:0,y:0,width:page.viewportSize().width,height:Math.floor(metrics.y)
  }});
  await page.locator('#clear').click();
  await expect(page.locator('#read')).toHaveText('0000');
  await page.locator('#invert').click();
  await expect(page.locator('#read')).toHaveText('FFFF');
  await page.locator('#play').click();
  await fit(page,375);
  await page.locator('#time').press('Home');
  await expect(page.locator('#diff')).toHaveText('1 changed');
  await page.locator('#time').press('End');
  await expect(page.locator('#verdict')).toHaveText('✓ Verified');
  for(const w of [320,349,350,351,375,390,479,480,481,749,750,751,768,879,880,881,959,960,961,1280]){
    await fit(page,w);
    await page.getByRole('button',{name:'Row 1, column 1'}).click({timeout:1500});
    await expect(page.locator('#verdict')).toHaveText('✓ Verified');
    await expect(page.locator('#read')).toHaveText(await page.locator('#hex').innerText());
    if(w===390)await page.screenshot({path:'build/phone.png',fullPage:true});
  }
});

test('paired local coverage and input boundaries',async({page})=>{
  await page.goto('/');
  await expect(page.locator('#verdict')).toHaveText('✓ Verified');
  await page.locator('#seed').fill('4294967296');
  await page.locator('#search').click();
  await expect(page.getByRole('alert')).toContainText('4294967295');
  await page.locator('#seed').fill('70001');
  await page.locator('#search').click();
  await expect(page.locator('#pairSeed')).toContainText('70001');
  await expect(page.locator('#linCount')).toHaveText('1,147 / 65,536');
  await expect(page.locator('#nonCount')).toHaveText('62,252 / 65,536');
  await page.locator('#seed').fill('0');
  await page.locator('#search').click();
  await expect(page.locator('#used')).toHaveText('0');
  await expect(page.locator('#verdict')).toHaveText('✓ Verified');
});

test('delayed merge at the third tick',async({page})=>{
  await page.goto('/');
  await page.getByRole('link',{name:/converge/}).click();
  await expect(page.locator('#count')).toHaveText('1 cell differs');
  await expect(page.locator('#difference .live')).toHaveCount(1);
  await page.locator('#play').click();
  for(const w of [320,359,360,361,375,390,619,620,621,719,720,721,759,760,761,768,959,960,961,1280]){
    await fit(page,w);
    await page.getByRole('button',{name:'Tick 2',exact:true}).click({timeout:1500});
    await expect(page.locator('#count')).toHaveText('2 cells differ');
    await expect(page.locator('#difference .live')).toHaveCount(2);
    await page.getByRole('button',{name:'Tick 3',exact:true}).click();
    await expect(page.locator('#count')).toHaveText('All 64 cells match');
    await expect(page.locator('#difference .live')).toHaveCount(0);
  }
  await page.screenshot({path:'build/merge.png',fullPage:true});
  await page.getByRole('button',{name:'Tick 6',exact:true}).click();
  await expect(page.locator('#count')).toHaveText('All 64 cells match');
  await page.getByRole('link',{name:/Back to solver/}).click();
  await expect(page.locator('#verdict')).toHaveText('✓ Verified');
});

test.describe('touch',()=>{
  test.use({hasTouch:true});
  test('reproduce a real miss and recover by touching a neighbour',async({page})=>{
    await page.goto('/#80015/D5F7');
    await expect(page.locator('#used')).toHaveText('80015',{timeout:2000});
    await expect(page.locator('#coverage')).toHaveText('65,535 / 65,536');
    await expect(page.locator('#hex')).toHaveText('D5F7');
    await expect(page.locator('#edit')).toHaveText('No matching edit in this window.');
    await expect(page.locator('#play')).toBeDisabled();
    await expect(page.locator('#read')).toHaveText('—');
    for(const w of [375,390,768,959,960,961,1280]){
      await fit(page,w);
      const button=page.getByRole('button',{name:'Row 1, column 1'});
      await button.tap();
      await expect(page.locator('#verdict')).toHaveText('✓ Verified');
      await expect(page.locator('#read')).toHaveText('55F7');
      await expect(page).toHaveURL(/#80015\/55F7$/);
      await page.locator('#play').tap();
      await button.tap();
      await expect(page.locator('#verdict')).toHaveText('Unreachable');
      await expect(page.locator('#time')).toBeDisabled();
    }
    await page.goto('/#80148/CFAD');
    await expect(page.locator('#used')).toHaveText('80148');
    await expect(page.locator('#verdict')).toHaveText('Unreachable');
    await page.locator('#clear').tap();
    await expect(page.locator('#verdict')).toHaveText('✓ Verified');
    await page.reload();
    await expect(page.locator('#read')).toHaveText('0000');
  });
});

test('linear parity certificate distinguishes zero, one, two and forbidden edits',async({page})=>{
  await page.goto('/#141/2EBD');
  const reason=page.locator('#certificate');
  await expect(reason).toContainText('already matches',{timeout:2500});
  const cell=j=>page.getByRole('button',{name:'Row 1, column '+j});
  await cell(1).click();
  await expect(reason).toContainText('One linear flip');
  await cell(1).click();
  await page.locator('#invert').click();
  await expect(reason).toContainText('two linear flips');
  await page.locator('#challenge').click();
  await expect(page.locator('#hex')).toHaveText('6EBD');
  await expect(reason).toContainText('top middle');
  await expect(reason).toContainText('impossible');
  await expect(page.locator('#verdict')).toHaveText('✓ Verified');
  for(const w of [320,375,390,749,750,751,768,1280]){
    await fit(page,w);
    await page.locator('#challenge').click();
    await expect(page.locator('#read')).toHaveText('6EBD');
  }
});

test('larger targets verify the last 4 by 5 drawing and closest larger solutions',async({page})=>{
  await page.goto('/');
  await page.getByRole('link',{name:/Larger drawings/}).click({timeout:2000});
  await expect(page.locator('#match')).toHaveText('Exact match');
  await expect(page.locator('#targetHex')).toHaveText('F9FD1');
  await expect(page.locator('#where')).toContainText('(9, 0)');
  await expect(page.locator('#marker')).toHaveAttribute('transform', 'translate(9.5 0.5)');
  await expect(page.locator('#where')).toContainText('5,850');
  await expect(page.locator('#verify')).toContainText('Verified');
  await page.locator('#draw button').first().click();
  await expect(page.locator('#targetHex')).toHaveText('79FD1');
  await expect(page.locator('#outputHex')).toHaveText('79FD1');
  for(const w of [320,375,390,599,600,601,719,720,721,759,760,761,768,959,960,961,1280]){
    await fit(page,w);
    await page.locator('#size8').click();
    await page.locator('#clear').click();
    await expect(page.locator('#match')).toHaveText('12 pixels away');
    await expect(page.locator('#outputHex')).toHaveText('1000081491380018');
    await fit(page,w);
    await page.locator('#invert').click();
    await expect(page.locator('#match')).toHaveText('13 pixels away');
    await expect(page.locator('#outputHex')).toHaveText('F7FDEFDEBDE52FFF');
    await expect(page.locator('#verify')).toContainText('Verified');
    await page.locator('#adopt').click();
    await expect(page.locator('#match')).toHaveText('Exact match');
    await expect(page.locator('#outputHex')).toHaveText(await page.locator('#targetHex').innerText());
    await fit(page,w);
    await page.locator('#size4').click();
    await page.locator('#example').click();
    await expect(page.locator('#verify')).toContainText('Verified');
    if(w===390)await page.screenshot({path:'build/scale-phone.png',fullPage:true});
  }
  for(const k of [5,6,8]){
    await page.locator('#size'+k).click();
    await expect(page.locator('#draw button')).toHaveCount(k*k);
    await page.locator('#clear').click();
    const expected={5:'0000800',6:'508040004',8:'1000081491380018'};
    await expect(page.locator('#outputHex')).toHaveText(expected[k]);
    await fit(page,600);
    await fit(page,601);
    await expect(page.locator('#outputHex')).toHaveText(expected[k]);
    await page.locator('#draw button').last().click();
    await expect(page.locator('#verify')).toContainText('Verified');
    await page.locator('#example').click();
    await expect(page.locator('#match')).toHaveText('Exact match');
  }
  await page.locator('#size4').click();
  await page.locator('#example').click();
  await fit(page,1280);
  await page.screenshot({path:'build/scale.png',fullPage:true});
  await page.getByRole('link',{name:/Back to solver/}).click();
  await expect(page.locator('#verdict')).toHaveText('✓ Verified');
});

test('inspect first changes, scrub the trace and paint one stroke', async ({page}) => {
  await page.goto('/#141/9FF6');
  await expect(page.locator('#verdict')).toHaveText('✓ Verified');
  const spread = page.getByRole('button',{name:'First change',exact:true});
  const live = page.getByRole('button',{name:'Difference',exact:true});
  await expect(spread).toHaveAttribute('aria-pressed','true');
  await expect(page.locator('#diff')).toHaveText('2,088 changed');
  const canvas = page.locator('#world');
  const original = await canvas.evaluate(el=>el.toDataURL());
  await live.click();
  await expect(live).toHaveAttribute('aria-pressed','true');
  expect(await canvas.evaluate(el=>el.toDataURL())).not.toBe(original);
  await page.locator('#time').press('Home');
  await expect(page.locator('#diff')).toHaveText('1 changed');
  await page.locator('#next').click();
  await expect(page.locator('#tick')).toHaveText('Tick 1 / 66');
  await page.locator('#prev').click();
  await expect(page.locator('#prev')).toBeDisabled();
  await spread.click();
  await page.locator('#time').press('End');
  await expect(page.locator('#next')).toBeDisabled();
  expect(await canvas.evaluate(el=>el.toDataURL())).toBe(original);
  await page.locator('#clear').click();
  const pos = async col => {
    const b = await page.getByRole('button',{name:'Row 1, column '+col}).boundingBox();
    return [b.x+b.width/2,b.y+b.height/2];
  };
  await page.mouse.move(...await pos(1));
  await page.mouse.down();
  await page.mouse.move(...await pos(4),{steps:14});
  await page.mouse.move(...await pos(2),{steps:10});
  await page.mouse.up();
  await expect(page.locator('#read')).toHaveText('F000');
  await page.getByRole('button',{name:'Row 1, column 1'}).press('Space');
  await expect(page.locator('#read')).toHaveText('7000');
  await page.locator('#play').click();
  for (const width of [320,373,374,375,390,559,560,561,719,720,721,767,768,769,819,820,821,959,960,961,1280]) {
    await fit(page,width);
    await live.click();
    await spread.click();
  }
  await page.locator('#time').press('End');
  await expect(page.locator('#verdict')).toHaveText('✓ Verified');
  await page.goto('/#80015/D5F7');
  await expect(page.locator('#verdict')).toHaveText('Unreachable');
  for(const id of ['next','prev','play','time']) await expect(page.locator('#'+id)).toBeDisabled();
});

test('apply one brush value across the larger grids, including the high bit',async({page})=>{
  await page.goto('/scale');
  await expect(page.locator('#match')).toHaveText('Exact match');
  for(const [w,n,hex] of [[4,20,'F0000'],[8,64,'FF00000000000000']]){
    await page.locator('#size'+w).click();
    await page.locator('#clear').click();
    const cells=page.locator('#draw button');
    await expect(cells).toHaveCount(n);
    const point=async i=>{
      const b=await cells.nth(i).boundingBox();
      return [b.x+b.width/2,b.y+b.height/2];
    };
    for(const expected of [hex, '0'.repeat(hex.length)]){
      await page.mouse.move(...await point(0));
      await page.mouse.down();
      await page.mouse.move(...await point(w-1));
      await page.mouse.move(...await point(0),{steps:6});
      await page.mouse.up();
      await expect(page.locator('#targetHex')).toHaveText(expected,{timeout:1500});
      await expect(page.locator('#verify')).toContainText('Verified');
    }
  }
});

test('keep the first solution and seed controls in view on short laptop displays',async({page})=>{
  await page.goto('/#141/9FF6');
  await expect(page.locator('#verdict')).toHaveText('✓ Verified');
  for (const [width,height] of [[1265,712],[1280,720],[1280,799],[1280,800],[1280,801],[1440,900]]) {
    await page.setViewportSize({width,height});
    for (const id of ['play','time','search','seed','target','read']) {
      const box=await page.locator('#'+id).boundingBox();
      expect(box.y+box.height,id+' at '+width+' × '+height).toBeLessThanOrEqual(height);
    }
  }
});

test('a damaged index entry leaves the drawing editable and the next replay intact',async({page})=>{
  const errors=[];
  page.on('pageerror',error=>errors.push(error.message));
  await page.route('**/data/4x5',async route=>{
    const response=await route.fetch();
    const data=await response.body();
    // substitute a valid edit for the wrong drawing, so the replay must catch it.
    data.writeUInt32LE(data.readUInt32LE(4*0xf9fd1),4*0x79fd1);
    await route.fulfill({response,body:data});
  });
  await page.goto('/scale');
  await expect(page.locator('#match')).toHaveText('Exact match');
  const cell=page.locator('#draw button').first();
  await cell.click();
  await expect(page.locator('#match')).toHaveText('Replay mismatch');
  await expect(page.locator('#targetHex')).toHaveText('79FD1');
  await expect(page.locator('#outputHex')).toHaveText('—');
  await expect(page.locator('#found .on, #found .miss')).toHaveCount(0);
  await expect(page.locator('#locator')).toBeHidden();
  await expect(page.locator('#adopt')).toBeHidden();
  await expect.soft(cell).toHaveAttribute('aria-pressed','false',{timeout:500});
  await cell.click();
  await expect(page.locator('#verify')).toContainText('Verified');
  await expect(page.locator('#outputHex')).toHaveText('F9FD1');
  await expect(page.locator('#locator')).toBeVisible();
  expect(errors).toEqual([]);
  await expect(page.locator('#found i')).toHaveCount(20);
  await expect(page.locator('#found .on')).toHaveCount(14);
});

for(const service of ['compare','solve']){
  test('editing after a failed '+service+' request keeps the status until retry',async({page})=>{
    await page.route('**/'+service+'/141',route=>route.fulfill({status:503,body:'Busy'}),{times:1});
    await page.goto('/#141/2EBD');
    const status=page.locator('#certificate');
    await expect(status).toHaveText('Comparison unavailable.');
    await page.getByRole('button',{name:'Row 1, column 2'}).click();
    await expect(page.locator('#hex')).toHaveText('6EBD');
    await expect(status).toHaveText('Comparison unavailable.',{timeout:500});
    await expect(page.locator('#challenge')).toBeDisabled();
    await expect(page.locator('#verdict')).toHaveText(service==='solve'?'Solver offline':'✓ Verified');
    await page.locator('#search').click();
    await expect(status).toContainText('top middle');
    await expect(page.locator('#challenge')).toBeEnabled();
    await expect(page.locator('#verdict')).toHaveText('✓ Verified');
  });
}
