import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericBinderTail
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackSuccBase
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitPushBase
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericVariableSample

/-! # Shift the arithmetic stack without extending the object environment

A dummy binder adds one to the displacement of every old variable. Its
new tag is made from the very zero used by the previous tag. This lets
the same tail rule work for every possible value of the new head.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.Rejection.Trail (Fits done)
open private Line.rename_plus Line.rename_number Line.rename_num Line.rename_pair Line.rename_ex Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {a u v w t i j x y z o r W N H D A R U T p b c σ τ τ' h j' r' z' u' : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest
open Least (someIn)
open Row.MP (sat satMap satDepth)
open Row.MP.Witness.Reach (Base)
open Row.MP.Tag (mapPair mapLit)
open GraphKit (depth_and depth_ex)
open GuardRewrite (Bi)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {Q : HF.Formula n}

open Source.Forcing.Arithmetic.Test (tagged)
open private Row.Unary.Alignment.pair from Q5Bounds.Q5.Lower.Frontend.CodeRowShiftTagged
open private Row.MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
open private nextSum from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitPushBase
open Row.Unary.Alignment (takeBoth)
open Row.Rejection.Term (tripleMap)

theorem withNumPair (A : Base Γ) (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (sq : depth Q ≤ 2000)
    (go : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
      Pf Δ (number 0) 0 → Pf Δ (pairF x.succ y.succ 0) 0 → Pf Δ (rename Fin.succ Q) d) :
    Pf Γ Q (d+4200) := by
  exact pad (takeBoth (Row.Unary.Alignment.pair A nx ny)
    (by rw [depth_ex,depth_and,Row.MP.Tag.size,AddAdvance.numDepth];decide) sq go) (by omega)

theorem withTailAnswer (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (one : Pf Γ (numeralF o 1) 0)
    (nj : Pf Γ (number j) 0) (nt : Pf Γ (number t) 0) (step : Pf Γ (successor j t) 0)
    (stack : Pf Γ (pairF h a b) 0) (nb : Pf Γ (number b) 0) (nu : Pf Γ (number u) 24)
    (old : Pf Γ (tagged 0 y j) 144)
    (hit : Pf Γ (CanHit (combined Rest.rest) 0 y a u) 144) (sq : depth Q ≤ 2000)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ l, Pf Δ (tagged 0 l (f t)) 0 →
      Pf Δ (CanHit (combined Rest.rest) 0 l (f b) (f u)) (2^237+1000) →
      Pf Δ (rename f Q) d) :
    Pf Γ Q (d+20000) := by
  let L := number u
  let M := plus j o t
  let r := Force.comp (Force.addContext Γ L) (Force.addContext (L::Γ) M)
  suffices v : Pf (M::L::Γ) Q (d+10000) from
    pad ((v.inlineProof (extra L (plusOne B.basis one nj step))).inlineProof nu) (by omega)
  refine pad (takeBoth (d:=d+9000) (extra M (extra L old))
    ((Row.MP.Tag.tagSize (by decide) ..).trans (by decide)) sq ?_) (by omega)
  intro Δ e zero src
  have J := Force.comp r e
  have nz := zero
  rw [numeralF] at nz
  have num := DecoderArithmetic.Commutative.emptyNumber (i:=0)
    (B.map J).basis.facts.data.basis.env nz.arithmetic
  refine pad (withNumPair (d:=d+200) (B.map J).basis (num.enlarge (by decide) (by decide))
    (pad (Row.MP.numMap J nt) (by decide)) (by rwa [depth_rename]) ?_) (by omega)
  intro Θ k nl pr
  let i := Force.comp J k
  let v := Force.comp e k
  have sum := carry v (get (Γ:=M::L::Γ) (p:=M) (d:=0) List.mem_cons_self)
  unfold M at sum
  rw [Line.rename_plus] at sum
  have tag := Row.Rejection.Gate.taggedAt (by decide) (mapLit k zero) pr
  have ans := carry i hit
  rw [canHitMap] at ans
  have res := tailHit (B.map i) reg add (mapLit k zero) (mapLit i one) sum (mapPair k src)
    pr (mapPair i stack) nl (Row.MP.numMap i nb)
    (Row.MP.numMap (a:=u) v (get (.tail _ List.mem_cons_self))) ans
  let P := tagged 0 0 t.succ.succ
  have out := go (Force.comp i (Force.addContext Θ P)) 0 (get List.mem_cons_self)
    (pad (extra P res) (by decide))
  rw [Line.rename_comp]
  exact pad (out.inlineProof tag) (by omega)

private theorem moveSample (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (one : Pf Γ (numeralF o 1) 0)
    (step : Pf Γ (successor w r) 0)
    (stack : Pf Γ (pairF h a b) 0) (nb : Pf Γ (number b) 0)
    (row : Pf Γ (assignRow (combined Rest.rest) T σ w a i u x y j) 0) :
    Pf Γ (assignedAt (combined Rest.rest) T σ r b i) (2^237+30000) := by
  have sg := combinedSize (Rest.small.trans (by decide))
  obtain ⟨nu,q,_,sz⟩ := Row.MP.parts row ((assignRowSize sg ..).trans (by decide))
  obtain ⟨nj,q,_,sz⟩ := Row.MP.parts q sz
  obtain ⟨sum,q,_,sz⟩ := Row.MP.parts q sz
  obtain ⟨tx,q,_,sz⟩ := Row.MP.parts q sz
  obtain ⟨value,q,_,sz⟩ := Row.MP.parts q sz
  obtain ⟨ty,hit,_⟩ := Row.MP.parts q sz
  let L := number j
  let e := Force.addContext Γ L
  suffices result : Pf (L::Γ) (assignedAt (combined Rest.rest) T σ r b i) (2^237+29000)
    from pad (result.inlineProof nj) (by decide)
  refine pad (withSuccAt (d:=2^237+28000) (B.map e).basis (u:=j) (get List.mem_cons_self)
    ((assignedAtSize sg ..).trans (by decide)) ?_) (by decide)
  intro Δ f nt inc
  rw [assignedAtMap]
  let ef := Force.comp e f
  have q := carry ef hit
  rw [canHitMap] at q
  have su := carry ef sum
  rw [Line.rename_plus] at su
  have upd := nextSum (B.map ef).basis (pad su (by decide)) (r':=r.succ) (carry ef step) inc
  refine pad (withTailAnswer (d:=2^237+1600) (B.map ef) reg add (mapLit ef one)
    (Row.MP.numMap (a:=j) f (get List.mem_cons_self)) nt inc (mapPair ef stack)
    (Row.MP.numMap ef nb) (Row.MP.numMap ef nu) (Row.MP.Tag.mapTag ef ty) q
    ((assignedAtSize sg ..).trans (by decide)) ?_) (by decide)
  intro m Θ g p l tag answer
  rw [assignedAtMap]
  have sum' := carry p upd
  rw [Line.rename_plus] at sum'
  have value' := carry (Force.comp ef p) value
  rw [tripleMap] at value'
  have tag' := Row.MP.Tag.mapTag (Force.comp ef p) tx
  exact pad (assignedAtIntro (d:=2^237+1000) sg
    (pad (Row.MP.numMap (Force.comp ef p) nu) (by decide)) (pad (Row.MP.numMap p nt) (by decide))
    (pad sum' (by decide)) (pad tag' (by decide))
    (pad value' (by decide)) (pad tag (by decide)) answer) (by decide)

theorem assignedShift (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (one : Pf Γ (numeralF o 1) 0)
    (step : Pf Γ (successor w r) 0)
    (stack : Pf Γ (pairF h a b) 0) (nb : Pf Γ (number b) 0)
    (old : Pf Γ (Assigned (combined Rest.rest) T σ N w a) 0) :
    Pf Γ (Assigned (combined Rest.rest) T σ N r b) (2^237+31000) := by
  have sg := combinedSize (Rest.small.trans (by decide))
  let L := HF.Formula.mem 0 N.succ
  let e := Strong.bind Γ L
  have q := carry e old
  rw [assignedMap] at q
  have v : Pf (L::Γ.map (rename Fin.succ))
      (assignedAt (combined Rest.rest) T.succ σ.succ r.succ b.succ 0) (2^237+30400) := by
    refine sample (d:=2^237+30000) sg q (i:=0) (get List.mem_cons_self)
      ((assignedAtSize sg ..).trans (by decide)) ?_
    intro m Δ f j u x y t src
    rw [assignedAtMap]
    let i := Force.comp e j
    have st := mapPair i stack
    have next := Row.MP.numMap i nb
    exact moveSample (B.map i) reg add (mapLit i one) (w:=f w.succ) (carry i step)
      st next src
  have result : Fits Γ (Assigned (combined Rest.rest) T σ N r b) (2^237+30406) :=
    (done v).imp.all
  exact result.pad (by decide) ((assignedSize sg ..).trans (by decide))

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
