import OneBit.NearSymmetry

/-!
replacement of an exterior edit with both reflected coordinates in the
small central square. the same distant edit works at every readout pixel.
-/
namespace OneBit.Near
open Wave Geometry General Readout

/-- one period in either direction suffices for the shifted coordinates. -/
def wrap (q x : Int) : Int :=
  if x < -2*q then x + 4*q else if 2*q ≤ x then x - 4*q else x

def adjusted (q : Int) (p d : Point) : Point :=
  ⟨wrap q (p.x+d.x), wrap q (p.y+d.y), d.t⟩

def raw (p d : Point) : Point := ⟨p.x+d.x,p.y+d.y,d.t⟩

private theorem bounds {q L x d : Int} (large : 2*L ≤ q)
    (lo : -L ≤ x) (hi : x < L) (a : -4*q ≤ d) (b : d ≤ 4*q) :
    -2*q ≤ wrap q (x+d) ∧ wrap q (x+d) < 2*q := by
  unfold wrap
  split
  · omega
  · split <;> omega

private theorem far {q L x d : Int} (large : 2*L ≤ q)
    (lo : -L ≤ x) (hi : x < L) (hd : band q d) :
    wrap q (x+d) < -q ∨ q ≤ wrap q (x+d) := by
  unfold band at hd
  unfold wrap
  split
  · omega
  · split <;> omega

theorem representative {q L : Int} {p d : Point} (large : 2*L ≤ q)
    (near : ¬outside L p) (ok : ready q p d) :
    valid q (adjusted q p d) ∧ outside q (adjusted q p d) := by
  obtain ⟨a,b,c,e,zone,t,_⟩ := ok
  unfold outside at near
  obtain ⟨xl,xh⟩ := bounds (x := p.x) large (by omega) (by omega) a b
  obtain ⟨yl,yh⟩ := bounds (x := p.y) large (by omega) (by omega) c e
  refine ⟨⟨xl,xh,yl,yh,t⟩,?_⟩
  simp only [outside,adjusted]
  rcases zone with l|r
  · have z := far (x := p.x) large (by omega) (by omega) l
    omega
  · have z := far (x := p.y) large (by omega) (by omega) r
    omega

private theorem mod_wrap (q a x : Int) :
    (a - (-wrap q x - 1)) % (4*q) = (a - (-x - 1)) % (4*q) := by
  unfold wrap
  split
  · rw [show a - (-(x+4*q) - 1) = a - (-x-1) + 4*q by omega, Int.add_emod_right]
  · split
    · rw [show a - (-(x-4*q) - 1) = a - (-x-1) - 4*q by omega, Int.sub_emod_right]
    · rfl

theorem same_source (q : Int) (p d : Point) :
    move (-(adjusted q p d).x-1) (-(adjusted q p d).y-1) (delta (4*q)) =
      move (-(raw p d).x-1) (-(raw p d).y-1) (delta (4*q)) := by
  funext a b
  simp only [move, delta, adjusted, raw, mod_wrap]
  rfl

theorem same_read (q w h : Int) (p d : Point) (u : Grid) :
    read q w h (adjusted q p d) u = read q w h (raw p d) u := by
  funext a b
  unfold General.read difference
  rw [same_source]
  rfl

/-- at each of the four sample positions the entire triple agrees. -/
private theorem tile_eq {q w h : Int} {p d : Point} (agreement : agrees q w h p d)
    (f : Triple → Bool) {a b : Int} (ha : inside w a) (hb : inside h b)
    (i j : Int) (hi : 0 ≤ i ∧ i ≤ 1) (hj : 0 ≤ j ∧ j ≤ 1) :
    tile (fun x y => f (triple (4*q) p.t x y)) (p.x+a+i) (p.y+b+j) =
    tile (fun x y => f (triple (4*q) d.t x y)) (p.x+d.x+a+i) (p.y+d.y+b+j) := by
  unfold inside at ha hb
  have x : samples w p.x (p.x+a+i) := by unfold samples; omega
  have x' : samples w p.x (p.x+a+i+1) := by unfold samples; omega
  have y : samples h p.y (p.y+b+j) := by unfold samples; omega
  have y' : samples h p.y (p.y+b+j+1) := by unfold samples; omega
  simp only [tile]
  rw [agreement _ _ x y, agreement _ _ x' y, agreement _ _ x y', agreement _ _ x' y']
  simp only [← Int.add_assoc, Int.add_comm d.x p.x, Int.add_comm d.y p.y]

theorem match_read {q w h : Int} {p d : Point} (u : Grid)
    (ws : w ≤ 2*q) (hs : h ≤ 2*q) (vp : valid q p) (ext : exterior w h p)
    (vz : valid q (adjusted q p d)) (zone : outside q (adjusted q p d))
    (ph : SamePhase p.t d) (agreement : agrees q w h p d) :
    read q w h (adjusted q p d) u = read q w h p u := by
  rw [same_read]
  funext a b
  have ha := a.property
  have hb := b.property
  have old := clears ws hs vp ext ha hb
  have new := clears ws hs vz (distant_exterior ws hs zone) ha hb
  rw [same_source] at new
  have side : 4*q = 2*(2*q) := by omega
  rw [side] at old new
  have before := pixel (2*q) p.x p.y a.val b.val p.t u old
  have after := pixel (2*q) (p.x+d.x) (p.y+d.y) a.val b.val d.t u new
  dsimp only at before after
  obtain ⟨dx,dy,dt⟩ := ph
  rw [← side] at before after
  rw [show (1+(p.x+d.x)+↑d.t)%2 = (1+p.x+↑p.t)%2 by omega,
    show (1+(p.y+d.y)+↑d.t)%2 = (1+p.y+↑p.t)%2 by omega] at after
  refine after.trans (Eq.trans ?_ before.symm)
  congr 1
  · exact (tile_eq agreement (fun z => z.1) ha hb
      ((1+p.x+p.t)%2) ((1+p.y+p.t)%2) (by omega) (by omega)).symm
  · exact (tile_eq agreement (fun z => z.1 ^^ z.2.1) ha hb
      (1-(1+p.x+p.t)%2) (1-(1+p.y+p.t)%2) (by omega) (by omega)).symm

/-- every exceptional exterior source has one distant representative for
its entire mask. all sizes and ages refer to the original torus. -/
theorem replace (k n : Nat) (w h : Int) (p : Point) (u : Grid)
    (ws : w ≤ 2*2^(n+1)) (hs : h ≤ 2*2^(n+1)) (vp : valid (2^(5+k)*2^(n+1)) p)
    (near : ¬outside (2^(n+1)) p) (ext : exterior w h p) :
    ∃ p', valid (2^(5+k)*2^(n+1)) p' ∧ outside (2^(5+k)*2^(n+1)) p' ∧
      read (2^(5+k)*2^(n+1)) w h p' u = read (2^(5+k)*2^(n+1)) w h p u := by
  have head : (2:Int) ≤ 2^(5+k) := by
    have z : (0:Int) < 2^k := Int.pow_pos (by decide)
    rw [Int.pow_add, show (2:Int)^5 = 32 by decide]
    omega
  have large := Int.mul_le_mul_of_nonneg_right head
    (Int.pow_nonneg (m := n+1) (by decide : (0:Int) ≤ 2))
  have positive : (0:Int) < 2^(n+1) := Int.pow_pos (by decide)
  obtain ⟨d,m,ph⟩ := simultaneous k n p.t vp.2.2.2.2
  obtain ⟨z,ok,e⟩ := orient _ _ _ _ _ _ m ph ws hs near ext
  obtain ⟨v,zone⟩ := representative large near ok
  refine ⟨_,v,zone,match_read u (by omega) (by omega) vp ext v zone ?_ e⟩
  exact ok.2.2.2.2.2.2

end OneBit.Near
