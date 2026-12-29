import OneBit.Sets

/-! exact bitset images. there is a bit for each pair of row and source tag.
    unlike a digest, a hit always carries a witness for its preimage. -/
namespace OneBit.Table
open Closure

def seed : Nat := collect (fun a => collect (fun b =>
  let k := 8*edge (edge root a) b
  if a%4 == b%4 then bit (k+2+a%4) else bit k ||| bit (k+1)) 8) 8

def dest (i d : Nat) : Nat :=
  let t := i%8
  8 * edge (i/8) d + (if t ≤ 1 ∨ t = 2+d%4 then t else 1)

def advance (s : Nat) := filterMap (8*size) s
  (fun i => collect (fun d => bit (dest i d)) 8)

def pick (s t : Nat) := collect (fun i =>
  if s.testBit (8*i+t) then bit i else 0) size

def render (s : Nat) := filterMap size s
  (fun i => collect (fun d => bit (pixel i d)) 8)

def bits (s : Nat) := (List.range 65536).filter s.testBit

def initial (a b : Nat) := expand (expand start a 2) b 2

theorem seed_entry (ok : Valid 0 size) {a b : Nat} (ha : a < 8) (hb : b < 8) :
    edge (edge root a) b < size ∧ value (edge (edge root a) b) = initial a b := by
  have e := entry ok start_ok.1 ha
  have f := entry ok e.1 hb
  exact ⟨f.1,by rw [f.2.1,e.2.1,start_ok.2]; rfl⟩

theorem seed_eq (ok : Valid 0 size) : base = decode (8*size) tagged seed := by
  apply same (sorted _) (order_tag ok _)
  intro z
  simp only [unique, List.mem_mergeSort, Std.HashSet.mem_toList,
    Std.HashSet.mem_ofList,List.contains_iff_mem,List.mem_flatMap, digits,
    List.mem_range,mem_decode,seed,hit]
  constructor
  · rintro ⟨a,ha,b,hb,h⟩
    obtain ⟨u,v⟩ := seed_entry ok ha hb
    simp only [initial] at v
    split at h
    · rename_i e
      simp only [List.mem_singleton] at h
      refine ⟨8*edge (edge root a) b + 2 + a%4,by omega,⟨a,ha,b,hb,by simp [e]⟩,?_⟩
      unfold tagged
      rw [show (8*edge (edge root a) b+2+a%4)/8 = edge (edge root a) b by omega]
      omega
    · rename_i e
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl
      · refine ⟨8*edge (edge root a) b,by omega,⟨a,ha,b,hb,by simp [e]⟩,?_⟩
        simp [tagged,v]
      · refine ⟨8*edge (edge root a) b+1,by omega,⟨a,ha,b,hb,by simp [e]⟩,?_⟩
        unfold tagged
        rw [show (8*edge (edge root a) b+1)/8 = edge (edge root a) b by omega]
        omega
  · rintro ⟨i,_,⟨a,ha,b,hb,h⟩,rfl⟩
    obtain ⟨u,v⟩ := seed_entry ok ha hb
    simp only [initial] at v
    refine ⟨a,ha,b,hb,?_⟩
    unfold tagged
    split <;> rename_i e <;> simp [e] at h ⊢ <;>
      rw [show i/8 = edge (edge root a) b by omega] <;> omega

theorem dest_eq (ok : Valid 0 size) {i d : Nat} (hi : i < 8*size) (hd : d < 8) :
    dest i d < 8*size ∧ tagged (dest i d) = extend (tagged i) d := by
  obtain ⟨u,v,_⟩ := entry ok (i:=i/8) (by omega) hd
  have a : tagged i / 8 = value (i/8) := by unfold tagged; omega
  have b : tagged i % 8 = i%8 := by unfold tagged; omega
  have c : dest i d / 8 = edge (i/8) d := by simp only [dest]; split <;> omega
  refine ⟨by omega,?_⟩
  simp only [extend,a,b]
  unfold tagged
  rw [c,v]
  simp only [dest]
  split <;> omega

theorem advance_eq (ok : Valid 0 size) (s : Nat) :
    step (decode (8*size) tagged s) = decode (8*size) tagged (advance s) := by
  apply same (sorted _) (order_tag ok _)
  intro z
  simp only [unique,List.mem_mergeSort,Std.HashSet.mem_toList,
    Std.HashSet.mem_ofList,List.contains_iff_mem,List.mem_flatMap,List.mem_map,
    digits,List.mem_range,mem_decode,advance,hitFilter,hit,bit_iff]
  constructor
  · rintro ⟨_,⟨i,hi,h,rfl⟩,d,hd,rfl⟩
    have f := dest_eq ok hi hd
    exact ⟨_,f.1,⟨i,hi,h,d,hd,rfl⟩,f.2⟩
  · rintro ⟨_,_,⟨i,hi,h,d,hd,rfl⟩,rfl⟩
    exact ⟨_,⟨i,hi,h,rfl⟩,d,hd,(dest_eq ok hi hd).2.symm⟩

theorem picked (s t j : Nat) :
    (pick s t).testBit j = true ↔ j < size ∧ s.testBit (8*j+t) = true := by
  simp only [pick,hit]
  constructor
  · rintro ⟨i,h,a⟩
    split at a
    · rw [bit_iff] at a; subst j; exact ⟨h,by assumption⟩
    · simp at a
  · rintro ⟨h,u⟩
    exact ⟨j,h,by simp [u]⟩

theorem pick_eq (ok : Valid 0 size) (s t : Nat) (ht : t < 8) :
    select t (decode (8*size) tagged s) = decode size value (pick s t) := by
  have o : ordered (select t (decode (8*size) tagged s)) := by
    rw [ordered,select,List.pairwise_map]
    apply ((order_tag ok s).filter _).imp_of_mem
    intro a b ha hb h
    simp at ha hb
    omega
  apply same o (order_val ok _)
  intro z
  simp only [select,List.mem_map,List.mem_filter,mem_decode,picked,beq_iff_eq]
  constructor
  · rintro ⟨_,⟨⟨i,hi,h,rfl⟩,a⟩,rfl⟩
    unfold tagged at *
    exact ⟨i/8,by omega,⟨by omega, by rwa [show 8*(i/8)+t = i by omega]⟩,by omega⟩
  · rintro ⟨i,hi,⟨_,h⟩,rfl⟩
    refine ⟨_,⟨⟨8*i+t,by omega,h,rfl⟩,?_⟩,?_⟩ <;>
      unfold tagged <;> rw [show (8*i+t)/8 = i by omega] <;> omega

theorem render_eq (ok : Valid 0 size) (s : Nat) :
    unique ((decode size value s).flatMap fun w => digits.map (readFour w))
      = bits (render s) := by
  apply same (sorted _) (List.pairwise_lt_range.filter _)
  intro z
  simp only [unique,List.mem_mergeSort,Std.HashSet.mem_toList,
    Std.HashSet.mem_ofList,List.contains_iff_mem,List.mem_flatMap,
    List.mem_filter,mem_decode,List.mem_map,digits,List.mem_range,render,
    hitFilter,hit,bit_iff]
  constructor
  · rintro ⟨_,⟨i,hi,h,rfl⟩,d,hd,rfl⟩
    obtain ⟨_,_,e,u⟩ := entry ok hi hd
    exact ⟨e ▸ u,i,hi,h,d,hd,e.symm⟩
  · rintro ⟨_,i,hi,h,d,hd,rfl⟩
    exact ⟨_,⟨i,hi,h,rfl⟩,d,hd,(entry ok hi hd).2.2.1.symm⟩

end OneBit.Table
