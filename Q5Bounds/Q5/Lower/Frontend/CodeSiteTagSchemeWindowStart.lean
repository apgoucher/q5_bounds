import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeWindowTail

/-! # The initial stack windows for Separation and Collection -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K fit pad carry get extra ap)
open SetArithmetic (rename)
open Row.MP (sat satMap satDepth)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Decoder (four four_map)
open MP.Witness.Reach (Base)
open Probe.Logic.Special.Alignment (bound boundMap boundSize same sameMap sameSize
  payload payloadMap payloadSize tagSmall index indexMap indexSize Address)
open private Line.rename_and Line.rename_ex Line.rename_number Line.rename_pair
  Line.rename_num Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n}
    {U D T s t i j h x y a b z r w p q u v l M : Fin n} {k form : Bool}

open Probe.Logic.Special.Alignment (extendBound shiftSame)
open Unary.Alignment (Push readAgree withTagZero takeBoth)
open HistoryAgreement.Graph (Ground)
open DecoderArithmetic.Commutative (pred decompose casesF)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
variable {s' t' c L R : Fin n}

open Probe.Logic.Special.Alignment (sameIntro zeroBound)
open Unary.Alignment (equalAt)
open Propositional (law)
variable {X : Fin n}
variable {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}

open private halvesStep from Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeWindow

/-- Both schemas have one final common variable. The prefix lemma receives
the actual successor witnesses supplied by the formula for the window. -/
private theorem endPrefix (C : Push Γ U T h s t u v) (nz : Pf Γ (number z) 0)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ i j, Pf Δ (number i) 0 → Pf Δ (successor (f z) i) 0 →
      Pf Δ (successor i j) 0 → Pf Δ (halves k (f T) (f s) (f t) (f z) i j) (2^234)) :
    Pf Γ (window k T u v z) (2^235) := by
  refine pad (windowIntro (d:=2^234+2^233+3600) ?_) (by decide)
  intro m Δ f e i j b zi ij jb
  let B := number i
  let D := number j
  let H := halves k (f T) (f s) (f t) (f z) i j
  let l := Force.addContext Δ B
  let r := Force.comp l (Force.addContext (B::Δ) D)
  let a := Force.comp r (Force.addContext (D::B::Δ) H)
  have ni := numericStep (C.base.map e) (MP.numMap e nz) zi
  have nj := numericStep ((C.base.map e).map l) (get List.mem_cons_self) (extra B ij)
  have first : Pf (B::Δ) H (2^234) :=
    go (Force.comp e l) i j (get List.mem_cons_self) (extra B zi) (extra B ij)
  have next := halvesStep (k:=k) (w:=f z) (i:=i) (j:=j) (h:=b) ((C.map e).map a)
    (get List.mem_cons_self) (extra H (extra D (extra B (MP.numMap e nz))))
    (extra H (extra D (extra B zi))) (get (.tail _ (.tail _ List.mem_cons_self)))
    (extra H (extra D (extra B ij))) (get (.tail _ List.mem_cons_self))
    (extra H (extra D (extra B jb)))
  exact pad (((next.inlineProof (extra D first)).inlineProof nj).inlineProof ni) (by decide)

private theorem sepWindow (A : Supplied Γ G S Λ) (paid : adjoinF ∈ Λ)
    (nz : Pf Γ (number z) 0) (zero : Pf Γ (empty z) 0)
    (lX : Pf Γ (.mem X (S 2)) 0) (lu : Pf Γ (.mem s (S 2)) 0)
    (lv : Pf Γ (.mem t (S 2)) 0)
    (ls : Pf Γ (ordered x X s) 0) (rt : Pf Γ (ordered b X t) 0)
    (C : Push Γ (S 2) (S 4) y s t u v) :
    Pf Γ (window false (S 4) u v z) (2^235) := by
  refine endPrefix C nz ?_
  intro m Δ f e i j ni _ ij
  have L := carry e ls
  have R := carry e rt
  rw [Order.renameOrdered] at L R
  have ez : Pf Δ (empty (f z)) 0 := carry e zero
  have tail := separateTail (A.map e) paid (carry e lX) (carry e lu) (carry e lv)
    L R ni ij
  exact pad ((zeroBound ez (f (S 4)) (f s) (f t)).andI tail
    (fit ((halvesSize false (f (S 4)) (f s) (f t) (f z) i j).trans (by decide)))) (by decide)

private theorem collWindow (A : Supplied Γ G S Λ) (paid : adjoinF ∈ Λ)
    (nz : Pf Γ (number z) 0) (zero : Pf Γ (empty z) 0)
    (lX : Pf Γ (.mem X (S 2)) 0) (lt : Pf Γ (.mem t (S 2)) 0)
    (rt : Pf Γ (ordered b X t) 0)
    (C : Push Γ (S 2) (S 4) y X t u v) (B : Push Γ (S 2) (S 4) h u v r w) :
    Pf Γ (window true (S 4) r w z) (2^235) := by
  refine endPrefix B nz ?_
  intro m Δ f e i j ni zi ij
  have R := carry e rt
  rw [Order.renameOrdered] at R
  have ez : Pf Δ (empty (f z)) 0 := carry e zero
  let F := far true (f (S 4)) (f X) (f t) i
  let l := Force.addContext Δ F
  have start : Pf Δ F (2^232+62) := collectTail (A.map e) paid (carry e lX) (carry e lt) R i
  have near := extendBound (C.map e) (pad (zeroBound ez _ _ _) (by decide))
    (pad (MP.numMap e nz) (by decide)) zi
  have tail := extendFar (k:=true) (z:=i) ((C.map e).map l) (get List.mem_cons_self)
    (extra F ni) (extra F ij)
  exact pad (near.andI (tail.inlineProof start)
    (fit ((halvesSize true (f (S 4)) (f u) (f v) (f z) i j).trans (by decide)))) (by decide)

/-- Cut the liveness of the actual ordered stack into the following argument.
Each new application can use its membership assumption at height zero. -/
private theorem withStack (A : Supplied Γ G S Λ)
    (lX : Pf Γ (.mem X (S 2)) 0) (lx : Pf Γ (.mem x (S 2)) 0)
    (o : Pf Γ (ordered x X s) 0)
    (go : ∀ {Δ : List (HF.Formula n)}, (∀ t ∈ Γ, t ∈ Δ) →
      Supplied Δ G S Λ → Pf Δ (.mem s (S 2)) 0 → Pf Δ P d) :
    Pf Γ P (8448+d) := by
  let V := HF.Formula.mem s (S 2)
  have i := Force.addContext Γ V
  have t := go (Δ:=V::Γ) (fun _ h => .tail _ h) (A.map i) (get List.mem_cons_self)
  exact t.inlineProof (liveStack A.ground (pad lX (by decide)) lx o)

private theorem pushing (A : Supplied Γ G S Λ) (paid : adjoinF ∈ Λ)
    (us : Pf Γ (.mem s (S 2)) 0) (ut : Pf Γ (.mem t (S 2)) 0)
    (uu : Pf Γ (.mem u (S 2)) 0) (uv : Pf Γ (.mem v (S 2)) 0)
    (ly : Pf Γ (.mem y (S 2)) 0)
    (left : Pf Γ (ordered y s u) 0) (right : Pf Γ (ordered y t v) 0) :
    Push Γ (S 2) (S 4) y s t u v :=
  ⟨A.basis,A.ground,A.laws _ paid,pad A.terms (by decide),pad us (by decide),
    pad ut (by decide),pad uu (by decide),pad uv (by decide),ly,left,right⟩

private theorem resultAt (mark : Pf Γ (body k U T D z p q) 120)
    (lu : Pf Γ (.mem u U) 0) (lv : Pf Γ (.mem v U) 0)
    (w : Pf Γ (window k T u v z) (2^235)) :
    Pf Γ (law (sat U D p u) (sat U D q v)) (2^235+100) := by
  have a := (DecoderArithmetic.done lu).and
    ((DecoderArithmetic.done lv).and (DecoderArithmetic.done w))
  have b : Pf Γ (agrees k U T u v z) (2^235+48) :=
    a (fit ((agreesSize ..).trans (by decide)))
  exact pad (bodyUse mark b) (by decide)

/-- Separation can replace the filler x by the separated subset b at
slot one, since the tested body ignores that slot. -/
theorem sepLaw (A : Supplied Γ G S Λ) (paid : adjoinF ∈ Λ)
    (nz : Pf Γ (number z) 0) (zero : Pf Γ (empty z) 0)
    (mark : Pf Γ (body false (S 2) (S 4) (S 3) z p p) 120)
    (lX : Pf Γ (.mem X (S 2)) 0) (lx : Pf Γ (.mem x (S 2)) 0)
    (lb : Pf Γ (.mem b (S 2)) 0) (ly : Pf Γ (.mem y (S 2)) 0)
    (ls : Pf Γ (ordered x X s) 0) (rt : Pf Γ (ordered b X t) 0)
    (ly₁ : Pf Γ (ordered y s u) 0) (ly₂ : Pf Γ (ordered y t v) 0) :
    Pf Γ (law (sat (S 2) (S 3) p u) (sat (S 2) (S 3) p v)) (2^236) := by
  refine pad (withStack (d:=2^235+50000) A lX lx ls ?_) (by decide)
  intro Δ i B us
  refine pad (withStack (d:=2^235+40000) B (lX.weaken i) (lb.weaken i) (rt.weaken i) ?_)
    (by decide)
  intro Θ j C ut
  have a : ∀ p ∈ Γ, p ∈ Θ := fun p h => j p (i p h)
  refine pad (withStack (d:=2^235+30000) C (us.weaken j) (ly.weaken a) (ly₁.weaken a) ?_)
    (by decide)
  intro Ξ k' E uu
  have g : ∀ p ∈ Γ, p ∈ Ξ := fun p h => k' p (a p h)
  refine pad (withStack (d:=2^235+100) E (ut.weaken k') (ly.weaken g) (ly₂.weaken g) ?_)
    (by decide)
  intro Ψ r' F uv
  have f : ∀ p ∈ Γ, p ∈ Ψ := fun p h => r' p (g p h)
  have l := us.weaken (fun p h => r' p (k' p (j p h)))
  have r := ut.weaken (fun p h => r' p (k' p h))
  have pr := pushing F paid l r (uu.weaken r') uv (ly.weaken f) (ly₁.weaken f) (ly₂.weaken f)
  exact resultAt (mark.weaken f) (uu.weaken r') uv
    (sepWindow F paid (nz.weaken f) (zero.weaken f) (lX.weaken f)
      l r (ls.weaken f) (rt.weaken f) pr)

/-- Collection inserts the collecting set b below y and the witness h,
hence the old tail starts one position later on the right. -/
theorem collLaw (A : Supplied Γ G S Λ) (paid : adjoinF ∈ Λ)
    (nz : Pf Γ (number z) 0) (zero : Pf Γ (empty z) 0)
    (mark : Pf Γ (body true (S 2) (S 4) (S 3) z p q) 120)
    (lX : Pf Γ (.mem X (S 2)) 0) (lb : Pf Γ (.mem b (S 2)) 0)
    (ly : Pf Γ (.mem y (S 2)) 0) (lh : Pf Γ (.mem h (S 2)) 0)
    (rt : Pf Γ (ordered b X t) 0)
    (ly₁ : Pf Γ (ordered y X u) 0) (ly₂ : Pf Γ (ordered y t v) 0)
    (lh₁ : Pf Γ (ordered h u r) 0) (lh₂ : Pf Γ (ordered h v w) 0) :
    Pf Γ (law (sat (S 2) (S 3) p r) (sat (S 2) (S 3) q w)) (2^236) := by
  refine pad (withStack (d:=2^235+50000) A lX lb rt ?_) (by decide)
  intro Δ i B ut
  refine pad (withStack (d:=2^235+40000) B (lX.weaken i) (ly.weaken i) (ly₁.weaken i) ?_)
    (by decide)
  intro Θ j C uu
  have a : ∀ p ∈ Γ, p ∈ Θ := fun p h => j p (i p h)
  refine pad (withStack (d:=2^235+30000) C (ut.weaken j) (ly.weaken a) (ly₂.weaken a) ?_)
    (by decide)
  intro Ξ k' E uv
  have g : ∀ p ∈ Γ, p ∈ Ξ := fun p h => k' p (a p h)
  refine pad (withStack (d:=2^235+20000) E (uu.weaken k') (lh.weaken g) (lh₁.weaken g) ?_)
    (by decide)
  intro Ψ r' F ur
  have f : ∀ p ∈ Γ, p ∈ Ψ := fun p h => r' p (g p h)
  refine pad (withStack (d:=2^235+100) F (uv.weaken r') (lh.weaken f) (lh₂.weaken f) ?_)
    (by decide)
  intro Φ l' H uw
  have e : ∀ p ∈ Γ, p ∈ Φ := fun p h => l' p (f p h)
  have v' := uv.weaken (fun p h => l' p (r' p h))
  have u' := uu.weaken (fun p h => l' p (r' p (k' p h)))
  have t' := ut.weaken (fun p h => l' p (r' p (k' p (j p h))))
  have one := pushing H paid (lX.weaken e) t' u' v' (ly.weaken e) (ly₁.weaken e) (ly₂.weaken e)
  have two := pushing H paid u' v' (ur.weaken l') uw (lh.weaken e) (lh₁.weaken e) (lh₂.weaken e)
  exact resultAt (mark.weaken e) (ur.weaken l') uw
    (collWindow H paid (nz.weaken e) (zero.weaken e) (lX.weaken e) t' (rt.weaken e) one two)

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
