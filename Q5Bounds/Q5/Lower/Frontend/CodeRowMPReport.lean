import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachAddressCong

/-! # The failed implication in a modus ponens report

A valid final comparison would make the right header G both J(s,C)
and J(i,J(7,J(B,A))). Pair projection therefore supplies the exact
implication parser on C, regardless of the two context indices s,i.
The failure survives any extension of the numerical context, including
the binders that introduce witnesses for the compiled comparison. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness.Mismatch
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open Strong (Pf ap get extra pad)
open DecoderArithmetic (Build done)
open Reach (Base)
open private Line.rename_ex Line.rename_and Line.rename_pair Line.rename_num
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {D c b a g s p q r i t z : Fin n}

theorem decode (D : Fin n) (body : Pf Γ (pairF b a p) d)
    (tag : Pf Γ (numeralF t 7) d) (node : Pf Γ (pairF t p c) d) :
    Pf Γ (readImp D c b a) (d+72) := by
  have cost := Strong.fit ((readDepth D c b a).trans (by decide))
  rw [Tag.readEq] at cost ⊢
  have h : Build Γ (tagged 7 c p) Strong.K (d+36) := by
    apply Build.one (d:=d+24) t
    rw [Line.rename_and,Line.rename_num,Line.rename_pair]
    have r := (done tag).and (done node)
    rw [Nat.max_self] at r
    exact r
  have k : Build Γ (Tag.binary 7 c b a) Strong.K (d+72) := by
    apply Build.one (d:=d+60) p
    rw [Line.rename_and,Line.rename_pair,tagged,Line.rename_ex,Line.rename_and,
      Line.rename_num,Line.rename_pair]
    have r := (done (pad body (show d ≤ d+36 by omega))).and h
    rw [Nat.max_self] at r
    exact r
  exact k cost

private theorem identify (A : Base Γ) (hdr : AddSeed.Pf Γ (pairF s c g) 48)
    (eq : AddSeed.Pf Γ (.eq z g) 0) (test : AddSeed.Pf Γ (pairF i q z) 48)
    (node : AddSeed.Pf Γ (pairF t p q) 48) :
    Pf Γ (pairF t p c) (2^225) := by
  have eq' := Reach.Pure.pairProject A eq test hdr q c (.inr ⟨rfl,rfl⟩)
  have E := A.facts.data.basis.env
  have j := Reach.Pure.pairChange A (AddSeed.pad (E.refl t) (by decide))
    (AddSeed.pad (E.refl p) (by decide)) eq' node
  exact j.enlarge (by decide) (by decide)

/-- The arithmetic step may be used at the full rank of the report.
Cut the four inputs into the numerical context before applying projection. -/
theorem projectHeader (A : Base Γ) (hdr : Pf Γ (pairF s c g) d)
    (eq : Pf Γ (.eq z g) d) (test : Pf Γ (pairF i q z) d) (node : Pf Γ (pairF t p q) d) :
    Pf Γ (pairF t p c) (d+(d+(d+(d+2^225)))) := by
  let H := pairF s c g
  let E := HF.Formula.eq z g
  let T := pairF i q z
  let N := pairF t p q
  have f := Force.comp (Force.addContext Γ H) (Force.comp (Force.addContext (H :: Γ) E)
    (Force.comp (Force.addContext (E :: H :: Γ) T) (Force.addContext (T :: E :: H :: Γ) N)))
  have u := identify (s:=s) (c:=c) (g:=g) (z:=z) (i:=i) (q:=q) (t:=t) (p:=p) (A.map f)
    (AddSeed.get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (AddSeed.get (.tail _ (.tail _ List.mem_cons_self)))
    (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  exact (((u.inlineProof (extra T (extra E (extra H node)))).inlineProof
    (extra E (extra H test))).inlineProof (extra H eq)).inlineProof hdr

structure Failure (Γ : List (HF.Formula n)) (g b a : Fin n) : Prop where
  deny : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ i t p q z : Fin m,
    Pf Δ (.eq z (f g)) (2^226) → Pf Δ (pairF i q z) (2^226) →
    Pf Δ (numeralF t 7) (2^226) → Pf Δ (pairF t p q) (2^226) →
    Pf Δ (pairF (f b) (f a) p) (2^226) → Pf Δ .bot (2^229)

theorem Failure.map (F : Failure Γ g b a) (e : Force.extend f Γ Δ) :
    Failure Δ (f g) (f b) (f a) := ⟨fun j => F.deny (Force.comp e j)⟩

theorem fails (A : Base Γ) (hdr : Pf Γ (pairF s c g) 48)
    (no : Pf Γ ((readImp D c b a).imp .bot) 0) : Failure Γ g b a := by
  constructor
  intro m Δ f u i t p q z eq test tag node body
  have j := projectHeader (A.map u) (pad (pairMap u hdr) (by decide)) eq test node
  have v := decode (f D) (pad body (by decide)) (pad tag (by decide)) j
  have h := Strong.carry u no
  rw [Tag.readEq,rename,Tag.binary,Line.rename_ex,Line.rename_and,Line.rename_pair,
    tagged,Line.rename_ex,Line.rename_and,Line.rename_num,Line.rename_pair] at h
  rw [Tag.readEq] at v
  exact pad (ap h v) (by decide)

abbrev denied := (readImp (24 : Fin 27) 0 4 20).imp .bot :: allRows

theorem atLine : Failure denied 3 4 20 := by
  have a : Base base := ⟨arithmetic.1,fun _ hu => closedIn hu⟩
  have i := Force.comp (into base 4) (Force.comp (into one 1)
    (Force.comp (into twoL 1) (Force.comp (into threeL 4) (into fourR 1))))
  have j := Force.addContext allRows ((readImp 24 0 4 20).imp .bot)
  exact fails (s:=1) (c:=0) (D:=24) (a.map (Force.comp i j))
    (extra _ (parts fourR 1).2.2) (get List.mem_cons_self)

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Mismatch
end
