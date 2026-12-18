import Q5Bounds.Q5.Lower.Frontend.CodeWitnessBlock

/-! # Keeping all eleven guards in the setup packet

The guarded existential block already supplies the order, name carrier,
and first four verifier names as hereditary objects. Keep their guards
next to the original links before closing the block.
-/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open RawAccessibleNames (guard)
open Source (Deduction)
open Line.Ground (atNames inductionF invariantF readout)
open private Paid Paid.proj Paid.pair Paid.first Paid.proof
  from Q5Bounds.Q5.Lower.Frontend.CodeLinkPack
open private memAt edgeAt inside applyBlock from Q5Bounds.Q5.Lower.Frontend.CodeLinkRequest
open private ForcedFinish.pairCap from Q5Bounds.Q5.Lower.Frontend.CodeForceApply

def fieldGuards : Form Env :=
  (guard (field 1)).conj <| (guard (field 2)).conj <| (guard (field 3)).conj <|
  (guard (field 4)).conj <| (guard (field 5)).conj <| (guard (field 6)).conj
    (guard (field 7))

def kept : Form Env := links.conj fieldGuards

private theorem guardsRank : formulaRank fieldGuards = 11 := rfl

private theorem joinRank (p q u : Form Env) (e : u = p.conj q)
    (h : formulaRank p + 2 ≤ 2^255) (hq : formulaRank q = 11) :
    formulaRank u + 2 ≤ 2^255 := by
  subst u
  exact ForcedFinish.pairCap h (by rw [hq]; decide)

private theorem kept255 : formulaRank kept + 2 ≤ 2^255 :=
  joinRank links fieldGuards kept rfl cap255 guardsRank

theorem keptRank : formulaRank kept + 2 ≤ 2^256 := kept255.trans (by decide)

private theorem keepFields (p : Form Env) :
    Paid (p :: guardedScope start 11) fieldGuards (2^255+4) 7 := by
  have one (i : Fin 11) : Paid (p :: guardedScope start 11) (guard (field i)) (2^255+4) 0 :=
    Paid.first (.there (guardRef start 11 i)) (by change 11 + 4 ≤ 2^255+4; decide)
  exact Paid.pair (one 1) (Paid.pair (one 2) (Paid.pair (one 3) (Paid.pair (one 4)
    (Paid.pair (one 5) (Paid.pair (one 6) (one 7))))))

/-- Assemble the new packet directly from the projections of the bare
tests. This leaves the eleven-binder elimination cost unchanged. -/
private theorem retain {F : Ctx} {Γ : Assumptions F}
    {a b i j s t o l c u v w y g : Form F} {k : Nat}
    (U : Ref Γ u) (V : Ref Γ v) (W : Ref Γ w) (Y : Ref Γ y)
    (h : formulaRank (full a b i j s (t.conj (o.conj l)) c u v w y) ≤ k)
    (extra : Paid (bare a b i j s (t.conj (o.conj l)) c :: Γ) g (k+4) 7) :
    Deduction (bare a b i j s (t.conj (o.conj l)) c :: Γ)
      (full a b i j s (t.conj (o.conj (l.conj g))) c u v w y) (k+4) 24 := by
  let p := bare a b i j s (t.conj (o.conj l)) c
  have P : Paid (p :: Γ) p (k+4) 0 :=
    Paid.first .here (Nat.add_le_add_right (bareRank h) _)
  simp only [full,formulaRank,max_le_iff] at h
  have A := Paid.first (Ref.there (q := p) U) (Nat.add_le_add_right h.1.1 4)
  have B := Paid.first (Ref.there (q := p) V) (Nat.add_le_add_right h.2.1.1.1 4)
  have C := Paid.first (Ref.there (q := p) W) (Nat.add_le_add_right h.2.1.2.1.1 4)
  have D := Paid.first (Ref.there (q := p) Y) (Nat.add_le_add_right h.2.1.2.2.1.1 4)
  obtain ⟨a',p₂⟩ := Paid.proj P
  obtain ⟨b',p₃⟩ := Paid.proj p₂
  obtain ⟨i',p₄⟩ := Paid.proj p₃
  obtain ⟨j',p₅⟩ := Paid.proj p₄
  obtain ⟨s',p₆⟩ := Paid.proj p₅
  obtain ⟨facts,c'⟩ := Paid.proj p₆
  obtain ⟨ind,rest⟩ := Paid.proj facts
  obtain ⟨out,link⟩ := Paid.proj rest
  have t' := Paid.pair ind (Paid.pair out (Paid.pair link extra))
  have law := Paid.pair (Paid.pair B i') (Paid.pair (Paid.pair C j') (Paid.pair (Paid.pair D s') t'))
  have h' := Paid.pair (Paid.pair A (Paid.pair a' b')) (Paid.pair law c')
  exact (Paid.proof h').enlarge le_rfl (by decide)

private theorem installKept (a b i j s t o l c p q r : Form Env)
    (hp : p = bare a b i j s (t.conj (o.conj l)) c)
    (hq : q = full a b i j s (t.conj (o.conj l)) c (guard (field 0))
      (guard (field 8)) (guard (field 9)) (guard (field 10)))
    (hr : r = full a b i j s (t.conj (o.conj (l.conj fieldGuards))) c (guard (field 0))
      (guard (field 8)) (guard (field 9)) (guard (field 10)))
    (old : formulaRank q ≤ 2^255) (cap : formulaRank r ≤ 2^255) :
    Deduction (guardedEx base 11 p :: start) (Telescope.witnesses base fields r) (2^256) 288 := by
  subst p q r
  have body := retain (guardRef start 11 0) (guardRef start 11 8)
    (guardRef start 11 9) (guardRef start 11 10) old (keepFields _)
  have room {n : Nat} (h : n ≤ 2^255) : n + 20 + 8*11 ≤ 2^256 := by omega
  exact moveBlock 11 _ _ (by decide) (room (bareRank old)) (room cap)
    (body.enlarge (by decide) le_rfl)

theorem keepGoal (producer : Deduction start goal (2^256) (2^256-253)) :
    Deduction start (request Line.acceptable (laws (attached kept))) (2^256) (2^256) :=
  applyBlock testsAt_rank (packetRank255 kept255)
    ((decode.run goal_rank producer).enlarge le_rfl (by decide))
    (installKept (memAt (η 0) (η 1)) edgeAt (inside 8) (inside 9) (inside 10)
      (atNames (inductionF (invariantF Line.acceptable)) fixed) (atNames readout η)
      links (check Line.acceptable) testsAt (packet Line.acceptable (laws (attached links)))
      (packet Line.acceptable (laws (attached kept))) rfl rfl rfl
      (packetRank255 cap255) (packetRank255 kept255))

end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
end
