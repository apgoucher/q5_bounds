import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEqHit
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEqualitySlots
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateNegation
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackSucc

/-! # Either sign of equality is witnessed by the two term rows -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra fit room)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename depth_and depth_ex)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.MP.Witness.Reach (Base)
open Row.MP (sat satDepth satMap)
open Row.Rejection.Trail (Fits done)
open HistoryAgreement.Graph (Ground)
open private Line.rename_number Line.rename_num Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {N H U D a b u v w t i j x y z o p q σ : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Source.Forcing.Arithmetic.Test (tagged)
open GuardRewrite (Bi)
open Row.MP.Tag (mapPair mapTag mapLit)
open Row.Rejection.Term (tripleMap)
open Least (someIn)
variable {τ T h c l r R Y Z : Fin n}

open MatrixEval (E)
open Index.Emit (Value)
open Q5Bounds.Choice.Relativize (rel)
open private MatrixEval.RejectRoot.Numeric.Emit.pure
  MatrixEval.RejectRoot.Numeric.Emit.shift
  from Q5Bounds.Q5.Lower.RootMatch
variable {η : Nat → Fin n} {ρ : Fin k → E} {μ : Fin k → Fin n}
  {α β : E} {e : Nat}

open private MatrixEval.RejectRoot.Numeric.Emit.ex MatrixEval.RejectRoot.Numeric.Emit.conj
  from Q5Bounds.Q5.Lower.RootMatch
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {w' x' h' o' z' r' u' τ' : Fin n}

open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
open private Least.liveNum from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeastGuardDrop

theorem compareStatus {P : HF.Formula n} (v : Bool) (sm : depth P ≤ 500)
    (a : Bi Γ (sat U D b σ) P K d)
    (sign : Pf Γ (Row.Propositional.signed v (sat U D b σ)) 0) :
    Pf Γ (Row.Propositional.signed v P) (d+4) := by
  have rk : GuardRewrite.rank K (sat U D b σ) P ≤ K := by
    simp only [GuardRewrite.rank,price,K,depth,satDepth];omega
  cases v with
  | true => exact pad (ap (a.forward.enlarge rk le_rfl) sign) (by omega)
  | false =>
    have bad := ap (extra P sign) (ap (extra P (a.backward.enlarge rk le_rfl))
      (get (d:=0) List.mem_cons_self))
    exact bad.impI.enlarge (max_le le_rfl (fit (by rw [depth,depth];omega))) (by omega)

theorem equalAnswered (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ)
    (tag : Pf Γ (numeralF t 3) 0) (zero : Pf Γ (numeralF z 0) 0)
    (pr : Pf Γ (pairF t r a) 0) (mid : Pf Γ (pairF z l r) 0) (args : Pf Γ (pairF x x' l) 0)
    (na : Pf Γ (number a) 0) (ny : Pf Γ (number y) 0) (no : Pf Γ (number o) 0)
    (nu : Pf Γ (number u) 0) (nv : Pf Γ (number v) 0)
    (one : Pf Γ (numeralF i 1) 0)
    (status : Bi Γ (sat (s 2) (s 3) b σ) (.eq u v) K (2^236+20000))
    (left : Pf Γ (CanHit (combined Rest.rest) 0 x y u) 5)
    (right : Pf Γ (CanHit (combined Rest.rest) 0 x' y v) 5) :
    Pf Γ (signed (combined Rest.rest) (s 2) (s 3) a b σ y o) (2^237+2^236+100) := by
  refine pad (bySign (d:=2^237+2^236+24) ?_) (by decide)
  intro sgn Δ e sign bit
  have lift : ∀ t ∈ Γ, t ∈ Δ := by
    intro p h
    have q := e p h
    rw [renameId] at q
    exact q
  let R := CanHit (combined Rest.rest) 0 x' y v
  let L := CanHit (combined Rest.rest) 0 x y u
  let P := Row.Propositional.signed sgn (.eq u v)
  let H := CanHit (combined Rest.rest) 1 a y o
  have holds : Pf Δ P (2^236+20000+4) :=
    compareStatus sgn (of_decide_eq_true rfl) (status.weaken lift) sign
  have j := Force.comp (Force.comp (Force.addContext Δ P) (Force.addContext _ L))
    (Force.addContext _ R)
  let f := Force.comp e j
  have got : Pf (R::L::P::Δ) H (2^237+2^236) :=
    eqHit (B.map f) reg add sgn (mapLit f tag) (mapLit f zero)
      (mapPair f pr) (mapPair f mid) (mapPair f args)
      (Row.MP.numMap f na) (Row.MP.numMap f ny) (Row.MP.numMap f no)
      (Row.MP.numMap f nu) (Row.MP.numMap f nv) (mapLit f one) (mapLit j bit)
      (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
      (get List.mem_cons_self)
  have u' := (got.inlineProof (extra L (extra P (right.weaken lift)))).inlineProof
    (extra P (left.weaken lift))
  have sm : depth H ≤ 1140 := (canHitSize (Prefix.sizeGood.trans (by decide))
    (k:=1) (by decide) a y o).trans (by decide)
  have ps : depth P ≤ 801 := Row.Propositional.signedSize sgn (of_decide_eq_true rfl)
  exact (holds.cut u').enlarge (by simp only [K,price,depth];omega) (by decide)

theorem equalResolved (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (fixed : Least.Fixed Γ Index.Emit.operator R (s 2) (s 2) (s 2) H)
    (tag : Pf Γ (numeralF t 3) 0) (zero : Pf Γ (numeralF z 0) 0)
    (pr : Pf Γ (pairF t r a) 0) (mid : Pf Γ (pairF z l r) 0) (args : Pf Γ (pairF x x' l) 0)
    (row : Pf Γ (entryF 1 H Y a b) 0)
    (live : Pf Γ (.mem σ (s 2)) 0)
    (na : Pf Γ (number a) 0) (ny : Pf Γ (number y) 0) (no : Pf Γ (number o) 0)
    (zw : Pf Γ (numeralF w 0) 0) (zw' : Pf Γ (numeralF w' 0) 0)
    (asn : Pf Γ (Assigned (combined Rest.rest) (s 4) σ N w y) 0)
    (asn' : Pf Γ (Assigned (combined Rest.rest) (s 4) σ N w' y) 0)
    (lu : Pf Γ (.mem u (s 2)) 0) (nu : Pf Γ (number u) 0) (nv : Pf Γ (number v) 0)
    (left : Pf Γ (total (combined Rest.rest) (s 2) (s 4) σ N w x u) 0)
    (right : Pf Γ (total (combined Rest.rest) (s 2) (s 4) σ N w' x' v) 0)
    (child : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) 0)
    (child' : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w' x' v) 0) :
    Pf Γ (signed (combined Rest.rest) (s 2) (s 3) a b σ y o) (2^237+2^236+80000) := by
  let P := signed (combined Rest.rest) (s 2) (s 3) a b σ y o
  let L := HF.Formula.mem y (s 2)
  let Q := P.imp .bot
  let h := Force.comp (Force.addContext Γ L) (Force.addContext _ Q)
  have no' : Pf (Q::L::Γ) .bot (2^237+2^236+70101) := by
    refine pad (Index.Emit.equal (d:=2^237+2^236+101) (B.basis.map h) (fixed.map h)
      (mapLit h tag) (mapLit h zero) (mapPair h pr) (mapPair h mid) (mapPair h args)
      (extra Q (extra L row)) ?_) (by decide)
    intro m Δ f e η p o₁ z₁ h₁ o₂ z₂ h₂ l r val eq
    let g := Force.comp h e
    have va := carry g asn
    have va' := carry g asn'
    have t := carry g child
    have t' := carry g child'
    rw [assignedMap] at va va'
    rw [emissionMap] at t t'
    have status := equalStatus (B.map g) add (carry g live) (carry g lu)
      (mapLit g zw) (mapLit g zw') va va' t t' l r val eq
    have l' := carry g left
    have r' := carry g right
    rw [totalMap] at l' r'
    have ly := carry e (get (Γ:=Q::L::Γ) (p:=L) (d:=0) (.tail _ List.mem_cons_self))
    have ny' := Row.MP.numMap g ny
    have ans := equalAnswered (B.map g) reg add (mapLit g tag) (mapLit g zero)
      (mapPair g pr) (mapPair g mid) (mapPair g args)
      (Row.MP.numMap g na) ny' (Row.MP.numMap g no) (Row.MP.numMap g nu) (Row.MP.numMap g nv)
      l.one status (useTotal l' ly ny' va) (useTotal r' ly ny' va')
    have bad := carry e (get (Γ:=Q::L::Γ) (p:=Q) (d:=0) List.mem_cons_self)
    unfold Q P at bad
    rw [rename,signedMap] at bad
    exact ap bad ans
  have sm : depth P ≤ 1140 := signedSize (Prefix.sizeGood.trans (by decide)) ..
  have r : Pf (L::Γ) P (2^237+2^236+70120) :=
    no'.impI.classical.enlarge (by simp only [Q,price,K,depth];omega) (by decide)
  exact pad (r.inlineProof (Least.liveNum B.ground ny)) (by decide)

theorem equality (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (fixed : Least.Fixed Γ Index.Emit.operator R (s 2) (s 2) (s 2) H)
    (tag : Pf Γ (numeralF t 3) 0) (zero : Pf Γ (numeralF z 0) 0)
    (pr : Pf Γ (pairF t r a) 0) (mid : Pf Γ (pairF z l r) 0) (args : Pf Γ (pairF x x' l) 0)
    (row : Pf Γ (entryF 1 H Y a b) 0)
    (live : Pf Γ (.mem σ (s 2)) 0)
    (na : Pf Γ (number a) 0) (ny : Pf Γ (number y) 0) (no : Pf Γ (number o) 0)
    (zw : Pf Γ (numeralF w 0) 0) (zw' : Pf Γ (numeralF w' 0) 0)
    (asn : Pf Γ (Assigned (combined Rest.rest) (s 4) σ N w y) 0)
    (asn' : Pf Γ (Assigned (combined Rest.rest) (s 4) σ N w' y) 0)
    (left : Pf Γ (Least.someIn (s 2) (output (combined Rest.rest) H.succ (s 2).succ
      (s 4).succ (s 3).succ σ.succ N.succ w.succ x.succ 0)) 5200)
    (right : Pf Γ (Least.someIn (s 2) (output (combined Rest.rest) H.succ (s 2).succ
      (s 4).succ (s 3).succ σ.succ N.succ w'.succ x'.succ 0)) 5200) :
    Pf Γ (signed (combined Rest.rest) (s 2) (s 3) a b σ y o) (2^238) := by
  have sg : depth (combined Rest.rest) ≤ 1000 := Prefix.sizeGood.trans (by decide)
  have sm := signedSize sg (s 2) (s 3) a b σ y o
  refine pad (withChild (H:=H) (U:=s 2) (T:=s 4) (D:=s 3)
    (d:=2^237+2^236+90000) sg left (sm.trans (by decide)) ?_) (by decide)
  intro m Δ f e u lu nu leftU childU
  have z := carry e right
  rw [resultRename] at z
  refine withChild (H:=f H) (U:=f (s 2)) (T:=f (s 4)) (D:=f (s 3))
    (d:=2^237+2^236+80000) sg z (by rw [depth_rename];omega) ?_
  intro n' Θ g h v _ nv rightV childV
  let p := Force.comp e h
  have row' := carry p row
  have l₁ := carry p asn
  have l₂ := carry p asn'
  have t := carry h leftU
  have c := carry h childU
  rw [entryMap] at row'
  rw [assignedMap] at l₁ l₂
  rw [totalMap] at t
  rw [emissionMap] at c
  rw [signedMap,signedMap]
  have ans := equalResolved (B.map p) reg add (fixed.map p)
    (mapLit p tag) (mapLit p zero) (mapPair p pr) (mapPair p mid) (mapPair p args)
    row' (carry p live) (Row.MP.numMap p na) (Row.MP.numMap p ny) (Row.MP.numMap p no)
    (mapLit p zw) (mapLit p zw') l₁ l₂ (carry h lu) (Row.MP.numMap h nu) nv t rightV c childV
  exact ans

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
