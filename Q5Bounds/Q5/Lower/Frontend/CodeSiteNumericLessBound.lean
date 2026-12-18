import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitRequests
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericQuantMeaningGuard
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLessCore

/-! # Reading strict order at the original and shifted assignments -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open Strong (Pf K pad carry ap get extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n : Nat} {Γ : List (HF.Formula n)}
  {u v w w' t i x y z o N H R p c σ τ z' : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest
open Row.MP (sat satMap satDepth)
open Row.MP.Tag (mapPair mapLit)
open GraphKit (depth_and)
open GuardRewrite (Bi)
open Row.Propositional (law)

/-- The auxiliary binder in the arithmetic translation of x < y is
interpreted by the very same equality row at every numerical head. -/
private theorem lessAtShort (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (paid : Row.Rejection.Term.law ∈ Λ)
    (fixed : Least.Fixed Γ Index.Emit.operator R (s 2) (s 2) (s 2) H)
    (fees : ∀ m, RawSeparate.sepF (Arithmetic.clause m) ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (nN : Pf Γ (number N) 0)
    (nu : Pf Γ (number u) 0) (nv : Pf Γ (number v) 0)
    (one : Pf Γ (numeralF w 1) 0) (one' : Pf Γ (numeralF w' 1) 0)
    (left : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) 0)
    (right : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w' y v) 0)
    (code : LessCode Γ x y c) (zero : Pf Γ (numeralF z 0) 0)
    (row : Pf Γ (entryF 1 H z c p) 0) :
    Bi Γ (sat (s 2) (s 3) p σ) (.mem u v) K (2^238+2^234) := by
  obtain ⟨z',o,two,three,ten,h,i,pair₁,k,l,m,q,r,d,b,t,w₀,z0,o1,t2,t3,t10,
    a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13⟩ := code
  let P := law (sat (s 2) (s 3) p σ) (.mem u v)
  let X := P.imp .bot
  have sp : depth P ≤ 2000 := by simp only [P,law,depth_and,depth,satDepth];decide
  let e := Force.addContext Γ X
  have fail : Pf (X::Γ) .bot (2^238+200000) := by

    refine pad (Index.Emit.quant (d:=2^238+120000) (B.basis.map e) (fixed.map e) false
      (extra X t10) (extra X zero) (extra X a13) (extra X a12) (extra X row) ?_) (by decide)
    intro o' Θ g f η value _ row' test eq
    let j := Force.comp e f
    let C := B.map j
    have left' := carry j left
    have right' := carry j right
    rw [emissionMap] at left' right'
    have sem := quantStatus (η:=η) false C add (carry j live) test eq
    have succ : SuccCode Γ h k z' o two i pair₁ := ⟨z0,o1,t2,a2,a3,a4⟩
    have db : DoubleCode Γ false x k r z' two two l m q := ⟨z0,t2,t2,a5,a6,a7,a8⟩
    have check : Rebase.Checks Θ (g (s 2)) (g (s 3)) (g σ) (η 18) (g u) (g v) :=
      Rebase.rowLaw C add paid (fixed.map j) fees (carry j live)
        (Row.MP.numMap j nN) (Row.MP.numMap j nu) (mapLit j one) (mapLit j one')
        left' right' (mapPair j a1) (succ.map j) (db.map j)
        (mapLit j t3) (mapPair j a11) (mapPair j a10) (mapPair j a9) row'
    have yes := Rebase.quantify (p:=η 18) C.basis C.ground (carry j live) (Row.MP.numMap j nu)
      (Row.MP.numMap j nv) check
    have result := Tag.bridge sem yes (by rw [satDepth];decide)
      ((quantifiedSize ..).trans (by decide)) (by rw [depth];decide)
    have no := carry f (get (Γ:=X::Γ) (p:=X) (d:=0) List.mem_cons_self)
    simp only [P,X,law,rename,Line.rename_and,satMap] at no
    exact pad (ap no (Tag.fromBi result (by rw [satDepth];decide)
      (by rw [depth];decide))) (by decide)
  have law : Pf Γ P (2^238+200020) :=
    fail.impI.classical.enlarge (by simp only [price,K,depth,X];omega) (by decide)
  exact (Tag.toBi law (by rw [satDepth];decide) (by rw [depth];decide)).pad (by decide)

theorem lessAt (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (paid : Row.Rejection.Term.law ∈ Λ)
    (fixed : Least.Fixed Γ Index.Emit.operator R (s 2) (s 2) (s 2) H)
    (fees : ∀ m, RawSeparate.sepF (Arithmetic.clause m) ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (nN : Pf Γ (number N) 0)
    (nu : Pf Γ (number u) 0) (nv : Pf Γ (number v) 0)
    (one : Pf Γ (numeralF w 1) 0) (one' : Pf Γ (numeralF w' 1) 0)
    (left : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) 0)
    (right : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w' y v) 0)
    (code : LessCode Γ x y c) (zero : Pf Γ (numeralF z 0) 0)
    (row : Pf Γ (entryF 1 H z c p) 0) :
    Bi Γ (sat (s 2) (s 3) p σ) (.mem u v) K (2^238+2^235) := by
  exact (lessAtShort B add paid fixed fees live nN nu nv one one' left right code zero row).pad (by decide)

/-- A bounded binder starts with a term computed two slots ahead. Moving to an
actual head consumes the first displacement. The comparison itself consumes
the second, so both generated variables are now tested at the right index. -/
theorem lessBound (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (paid : Row.Rejection.Term.law ∈ Λ)
    (fixed : Least.Fixed Γ Index.Emit.operator R (s 2) (s 2) (s 2) H)
    (fees : ∀ m, RawSeparate.sepF (Arithmetic.clause m) ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (arg : Pf Γ (.mem i (s 2)) 0)
    (ord : Pf Γ (ordered i σ τ) 0) (fresh : Pf Γ (.mem τ (s 2)) 0)
    (nN : Pf Γ (number N) 0) (ni : Pf Γ (number i) 0)
    (nu : Pf Γ (number u) 0) (two : Pf Γ (numeralF t 2) 0)
    (term : Pf Γ (emission H (s 2) (s 4) (s 3) σ N t x u) 0)
    (zero : Pf Γ (numeralF z' 0) 0) (one : Pf Γ (numeralF o 1) 0)
    (var₁ : Pf Γ (pairF z' o w) 0) (zeroRow : Pf Γ (numeralF z 0) 0)
    (code : LessCode Γ w x c) (row : Pf Γ (entryF 1 H z c p) 0) :
    Bi Γ (sat (s 2) (s 3) p τ) (.mem i u) K (2^238+2^235) := by
  let P := law (sat (s 2) (s 3) p τ) (.mem i u)
  have sp : depth P ≤ 2000 := by simp only [P,law,depth_and,depth,satDepth];decide
  refine (Tag.toBi (d:=2^238+2^234+2500) ?_ (by rw [satDepth];decide)
    (by rw [depth];decide)).pad (by decide)
  refine pad (withSuccAt (Q:=P) (d:=2^238+2^234+1200) B.basis nN sp ?_) (by decide)
  intro Δ a nN' sn
  let C := B.map a
  have h := carry a ord
  rw [Order.renameOrdered] at h
  have t' := carry a term
  rw [emissionMap] at t'

  have l := Rebase.headEmission C add (fixed.map a) (carry a live) (carry a arg)
    h (carry a fresh) (Row.MP.numMap a nN) sn (by decide)
    (mapLit a zero) (mapLit a one) (mapPair a var₁)
  have r := Rebase.rebaseLit C add (carry a live) h (carry a fresh) (Row.MP.numMap a nN) sn
    (by decide) (mapLit a one) (mapLit a two) t'
  have source := carry a row
  rw [entryMap] at source
  let L := emission H.succ (s 2).succ (s 4).succ (s 3).succ τ.succ 0 o.succ w.succ i.succ
  let Y := emission H.succ (s 2).succ (s 4).succ (s 3).succ τ.succ 0 o.succ x.succ u.succ
  let j := Force.comp a (Force.comp (Force.addContext Δ L) (Force.addContext _ Y))
  have b := lessAtShort (B.map j) add paid (fixed.map j) fees
    (carry j fresh) (extra Y (extra L nN')) (Row.MP.numMap j ni) (Row.MP.numMap j nu)
    (mapLit j one) (mapLit j one) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    (code.map j) (mapLit j zeroRow) (extra Y (extra L source))
  have b₀ : Pf (Y::L::Δ) (rename Fin.succ P) (2^238+2^234+24) := by
    simp only [P,law,rename,Line.rename_and,satMap]
    exact Tag.fromBi b (by rw [satDepth]; decide) (by rw [depth]; decide)
  have sq : depth (rename Fin.succ P) ≤ 2000 := by rw [depth_rename]; exact sp
  have c₀ := Rebase.cut (extra L r) ((emissionSize ..).trans (by decide)) sq b₀
  exact pad (Rebase.cut l ((emissionSize ..).trans (by decide)) sq c₀) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end

