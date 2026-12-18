import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackSuccEmission
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitRequests
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericDouble
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEqualityAt
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLessAtHead

/-! # Evaluating the equality row inside the strict-order test -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open Strong (Pf K pad carry ap get extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open private Line.rename_plus Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n k : Nat} {Γ : List (HF.Formula n)}
  {a u v w t x y z o r W N H R p b c σ h z' : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest
open Row.MP (sat satMap satDepth)
open Row.MP.Tag (mapPair mapLit)
open GraphKit (depth_and)
open GuardRewrite (Bi)

open private Least.liveNum from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeastGuardDrop
variable {w' N' σ' : Fin n}

open Row.Propositional (law)
namespace Rebase

theorem rebaseLit (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (ord : Pf Γ (ordered a σ σ') 0)
    (fresh : Pf Γ (.mem σ' (s 2)) 0) (nN : Pf Γ (number N) 0)
    (sn : Pf Γ (successor N N') 0) (hk : k ≤ 1)
    (low : Pf Γ (numeralF w k) 0) (high : Pf Γ (numeralF w' (k+1)) 0)
    (child : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w' x u) 0) :
    Pf Γ (emission H (s 2) (s 4) (s 3) σ' N' w x u) (2^235+83000) := by
  let P := successor w w'
  have t := rebaseEmission (w:=w) (B.map (Force.addContext Γ P)) add
    (extra P live) (extra P ord) (extra P fresh) (extra P nN) (extra P sn)
    (get List.mem_cons_self) (extra P child)
  exact t.inlineProof (nextLit B.basis hk low high)

variable {l q t' a' b' c' : Fin n}

private theorem sumAt (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (paid : Row.Rejection.Term.law ∈ Λ)
    (fixed : Least.Fixed Γ Index.Emit.operator R (s 2) (s 2) (s 2) H)
    (fees : ∀ m, RawSeparate.sepF (Arithmetic.clause m) ∈ Λ)
    (code : DoubleCode Γ false x y l z t' t a b c)
    (left : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) (2^235+83000))
    (right : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w y v) (2^237+300))
    (nu : Pf Γ (number u) 0) (nv : Pf Γ (number v) 0)
    (sum : Pf Γ (plus u v W) 0) :
    Pf Γ (emission H (s 2) (s 4) (s 3) σ N w l W) (2^237+2000) := by
  let L := emission H (s 2) (s 4) (s 3) σ N w x u
  let Y := emission H (s 2) (s 4) (s 3) σ N w y v
  let U := HF.Formula.mem u (s 2)
  let V := HF.Formula.mem v (s 2)
  let i := Force.comp (Force.addContext Γ L) (Force.comp (Force.addContext _ Y)
    (Force.comp (Force.addContext _ U) (Force.addContext _ V)))
  have q := doubleEmission (σ:=σ) (N:=N) (w:=w) (u:=u) (v:=v) (W:=W)
    (B.map i) add paid (fixed.map i) fees (code.map i)
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self) (extra V (extra U (extra Y (extra L sum))))

  have r := q.inlineProof (extra U (extra Y (extra L (Least.liveNum B.ground nv))))
  have a := r.inlineProof (extra Y (extra L (Least.liveNum B.ground nu)))
  have j := cut (extra L right) ((emissionSize ..).trans (by decide))
    ((emissionSize ..).trans (by decide)) a
  exact pad (cut left ((emissionSize ..).trans (by decide))
    ((emissionSize ..).trans (by decide)) j) (by decide)

private theorem succAt (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (paid : Row.Rejection.Term.law ∈ Λ)
    (fixed : Least.Fixed Γ Index.Emit.operator R (s 2) (s 2) (s 2) H)
    (code : SuccCode Γ x y z o t a b)
    (child : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) (2^236+2^220))
    (lu : Pf Γ (.mem u (s 2)) 0) (step : Pf Γ (successor u v) 0) :
    Pf Γ (emission H (s 2) (s 4) (s 3) σ N w y v) (2^237+300) := by
  let P := emission H (s 2) (s 4) (s 3) σ N w x u
  let i := Force.addContext Γ P
  have out := succEmission (σ:=σ) (N:=N) (w:=w) (B.map i) add paid (fixed.map i)
    (code.map i) (get List.mem_cons_self) (extra P lu) (extra P step)
  exact pad (cut child ((emissionSize ..).trans (by decide))
    ((emissionSize ..).trans (by decide)) out) (by decide)

private theorem equalAt (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (paid : Row.Rejection.Term.law ∈ Λ)
    (fixed : Least.Fixed Γ Index.Emit.operator R (s 2) (s 2) (s 2) H)
    (live : Pf Γ (.mem σ (s 2)) 0) (nu : Pf Γ (number u) 0) (nN : Pf Γ (number N) 0)
    (left : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) (2^237+2000))
    (right : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w y v) (2^235+83000))
    (zero : Pf Γ (numeralF w 0) 0) (tag : Pf Γ (numeralF t 3) 0)
    (outer : Pf Γ (pairF t h a) 0) (inner : Pf Γ (pairF w l h) 0)
    (args : Pf Γ (pairF x y l) 0) (row : Pf Γ (entryF 1 H z a b) 0) :
    Bi Γ (sat (s 2) (s 3) b σ) (.eq u v) K (2^237+10000) := by
  let P := law (sat (s 2) (s 3) b σ) (.eq u v)
  have sp : depth P ≤ 2000 := by simp only [P,law,depth_and,depth,satDepth];decide
  let L := emission H (s 2) (s 4) (s 3) σ N w x u
  let Y := emission H (s 2) (s 4) (s 3) σ N w y v
  let M := HF.Formula.mem u (s 2)
  let X := P.imp .bot
  let e := Force.comp (Force.addContext Γ L) (Force.comp (Force.addContext _ Y)
    (Force.comp (Force.addContext _ M) (Force.addContext _ X)))
  let Θ := X::M::Y::L::Γ
  have src : Pf Θ X 0 := get List.mem_cons_self

  have fail : Pf Θ .bot (2^236+110000) := by
    let ext {P : HF.Formula n} (a : Pf Γ P 0) :=
      extra X (extra M (extra Y (extra L a)))
    refine pad (Index.Emit.equal (d:=2^236+40000) (B.basis.map e) (fixed.map e)
      (ext tag) (ext zero) (ext outer) (ext inner) (ext args) (ext row) ?_) (by decide)
    intro m Δ g j η k o z₁ h₁ o' z₂ h₂ l r val eq
    have a₀ : Pf Θ L 0 := get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
    have b₀ : Pf Θ Y 0 := get (.tail _ (.tail _ List.mem_cons_self))
    have lu : Pf Θ M 0 := get (.tail _ List.mem_cons_self)
    have aa := carry j a₀
    have bb := carry j b₀
    unfold L at aa
    unfold Y at bb
    rw [emissionMap] at aa bb
    have ok := equalStatusAt (η:=η) (B.map (Force.comp e j)) add paid (carry j (ext live))
      (carry j lu) (mapLit j (ext zero)) (mapLit j (ext zero))
      (Row.MP.numMap j (ext nN)) aa bb l r val eq
    have no := carry j src
    simp only [X,P,law,rename,Line.rename_and,satMap] at no
    exact pad (ap no (Tag.fromBi ok (by rw [satDepth];decide) (by rw [depth];decide))) (by decide)
  have v₀ : Pf (M::Y::L::Γ) P (2^236+110010) :=
    fail.impI.classical.enlarge (by simp only [price,K,depth,X];omega) (by decide)
  have t := v₀.inlineProof (extra Y (extra L (Least.liveNum B.ground nu)))
  have q := cut (extra L right) ((emissionSize ..).trans (by decide)) sp t
  have out := cut left ((emissionSize ..).trans (by decide)) sp q
  exact (Tag.toBi out (by rw [satDepth];decide) (by rw [depth];decide)).pad (by decide)

theorem rowLaw (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (paid : Row.Rejection.Term.law ∈ Λ)
    (fixed : Least.Fixed Γ Index.Emit.operator R (s 2) (s 2) (s 2) H)
    (fees : ∀ m, RawSeparate.sepF (Arithmetic.clause m) ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (nN : Pf Γ (number N) 0)
    (nu : Pf Γ (number u) 0) (one : Pf Γ (numeralF w 1) 0) (one' : Pf Γ (numeralF w' 1) 0)
    (left : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) 0)
    (right : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w' y v) 0)
    (head : Pf Γ (pairF z z h) 0) (succ : SuccCode Γ h l z o t a b)
    (db : DoubleCode Γ false x l q z t t a' b' c')
    (tag : Pf Γ (numeralF t' 3) 0) (outer : Pf Γ (pairF t' p c) 0)
    (inner : Pf Γ (pairF z r p) 0) (args : Pf Γ (pairF q y r) 0)
    (row : Pf Γ (entryF 1 H z' c W) 0) :
    Checks Γ (s 2) (s 3) σ W u v := by
  intro m Δ f e i j k τ _ nj nk si sum li ord fresh
  let P := law (sat (f (s 2)) (f (s 3)) (f W) τ) (.eq k (f v))
  have sp : depth P ≤ 2000 := by simp only [P,law,depth_and,depth,satDepth];decide
  refine (Tag.toBi (d:=2^237+20000) ?_ (by rw [satDepth];decide)
    (by rw [depth];decide)).pad (by decide)

  refine pad (withSuccAt (Q:=P) (d:=2^237+11000) (B.map e).basis (Row.MP.numMap e nN)
    sp ?_) (by decide)
  intro Θ a nN' sn
  let k' := Force.comp e a
  let C := B.map k'
  have oo := carry a ord
  rw [Order.renameOrdered] at oo
  have A := carry k' left
  have Y := carry k' right
  rw [emissionMap] at A Y
  have z₀ := mapLit k' succ.zero
  have x' := rebaseLit C add (carry k' live) oo (carry a fresh) (Row.MP.numMap k' nN)
    sn (by decide) z₀ (mapLit k' one) A
  have y' := rebaseLit C add (carry k' live) oo (carry a fresh) (Row.MP.numMap k' nN)
    sn (by decide) z₀ (mapLit k' one') Y
  have v₀ := headEmission C add (fixed.map k') (carry k' live) (carry a li) oo
    (carry a fresh) (Row.MP.numMap k' nN) sn (by decide) z₀ z₀ (mapPair k' head)
  have v₁ := succAt (v:=j.succ) C add paid (fixed.map k') (succ.map k') v₀ (carry a li)
    (carry a si)
  have plus' := carry a sum
  rw [Line.rename_plus] at plus'
  have plus₀ := sumAt C add paid (fixed.map k') fees (db.map k') x' v₁ (Row.MP.numMap k' nu)
    (Row.MP.numMap a nj) plus'
  have r := carry k' row
  rw [entryMap] at r
  have y₀ := equalAt C add paid (fixed.map k') (carry a fresh) (Row.MP.numMap a nk) nN'
    plus₀ y' z₀ (mapLit k' tag) (mapPair k' outer) (mapPair k' inner) (mapPair k' args) r
  simp only [P,law,Line.rename_and,rename,satMap]
  exact pad (Tag.fromBi y₀ (by rw [satDepth];decide) (by rw [depth];decide)) (by decide)

end Rebase

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
