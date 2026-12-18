import Q5Bounds.Q5.Lower.Frontend.CodeSetSearchOutput
import Q5Bounds.Q5.Lower.Frontend.CodeSetSearchRename
import Q5Bounds.Q5.Lower.Frontend.CodeExtractNumeral
import Q5Bounds.Q5.Lower.Frontend.CodeExtractPack
import Q5Bounds.Q5.Lower.Frontend.CodeSetExtractDepth
import Q5Bounds.Q5.Lower.Frontend.CodeSetPrepareData
import Q5Bounds.Q5.Lower.Frontend.CodeSetSupply

/-! # The return deduction with a single local law for numerical witnesses -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search
open Q5Bounds.Q5.Lower LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_rename)
open Force (Site Pf K T named tr checkAt pad carry)
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open private Line.rename_comp Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private reflectNumbers from Q5Bounds.Q5.Lower.Frontend.CodeSetSearchOutput

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {x a : Fin n} {u : HF.Formula 3} {Ω : List (HF.Formula 1)}

private theorem checkMap (i : Force.extend f Γ Δ) (h : Pf Γ (checkAt x a) d) :
    Pf Δ (checkAt (f x) (f a)) d := by
  have t := carry i h
  rw [checkAt,Line.rename_comp,SetArithmetic.three_map] at t
  exact t

def returnSite : Site 12 := destination orderSlots

private def inputName : Fin 1 → Fin 12 := fun _ => 4

private theorem asTest (u : HF.Formula 3) :
    forced u = tr returnSite 0 inputName (bothNat u) := by
  rw [forced,Restricted.test,Line.Ground.renameTranslate]
  have slots : Atomic.five (0 : Fin 12) 1 2 3 4 ∘ Restricted.slots = inputName :=
    funext (Fin.cases rfl fun j => j.elim0)
  rw [slots]
  rfl

private theorem firstNames {w : Site n} {z : Fin n}
    (h : Pf Γ (named w z) T) : ∀ i : Fin 1, Pf Γ (named w ((fun _ => z) i)) (T+64) :=
  fun _ => pad h (by omega)

theorem packageRoom (σ : Fin 4 → Fin n) (small : depth u ≤ 2^244) :
    price (rename σ (bothNat (checked u))) + 64 ≤ K := by
  have cap := checkedPrice (small.trans (by decide : 2^244 ≤ 2^250))
  rw [price,depth_rename]
  unfold price at cap
  unfold K
  omega

private theorem finishNames {w : Site n} {τ : Fin 2 → Fin n}
    (h : Pf Γ (named w (τ 0)) T) (g : Pf Γ (named w (τ 1)) T) :
    ∀ i : Fin 2, Pf Γ (named w (τ i)) (T+64) := by
  intro i
  exact Fin.cases (pad h (by omega)) (Fin.cases (pad g (by omega)) fun k => k.elim0) i

theorem decideLast {σ : Fin 4 → Fin n} {τ : Fin 2 → Fin n} {b q : Fin n}
    (o : Force.Preorder Γ (destination σ)) (laws : Force.Laws Γ (destination σ))
    (eqs : Force.Congruence Γ (destination σ)) (dec : Force.Decisions Γ (destination σ))
    (small : depth u ≤ 2^244) (nb : Pf Γ (number b) T)
    (cy : Pf Γ (checkAt (τ 0) b) T) (cz : Pf Γ (checkAt (τ 1) (σ 3)) T)
    (ny : Pf Γ (named (destination σ) (τ 0)) T) (nz : Pf Γ (named (destination σ) (τ 1)) T)
    (v : Pf Γ (Force.valid (destination σ) q) T)
    (answer : Pf Γ (tr (destination σ) q τ (@someNat 2 u)) (2^252)) :
    Pf Γ (rename σ (bothNat (checked u))) (2^252+544) := by
  refine pad (d:=max (max (2^252) (2^252+288)) (2^248) + 256) ?_ (by decide)
  have step := Force.decideSomeNat (n:=n) (r:=2) (u:=u) (e:=2^252) (d:=2^252+288)
    (w:=destination σ) (p:=q) (Γ:=Γ) (goal:=rename σ (bothNat (checked u)))
    (σ:=τ) o laws eqs dec v (finishNames (τ:=τ) ny nz)
    (small.trans (by decide)) (packageRoom σ small) answer
  apply step
  intro l Λ g j a x t na cx nx vt hit
  have shift : (Fin.cases x (g ∘ τ) : Fin 3 → Fin l) =
      three x (g (τ 0)) (g (τ 1)) := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun b => b.elim0))) i
  rw [shift] at hit
  have nb' := carry j nb
  rw [Line.rename_number] at nb'
  have cy' := checkMap j cy
  have cz' := checkMap j cz
  have ny' := carry j ny
  have nz' := carry j nz
  rw [Line.rename_comp]
  exact repack (σ:=g ∘ σ) (a:=a) (b:=g b) (x:=x) (y:=g (τ 0)) (z:=g (τ 1)) (t:=t)
    (small.trans (by decide)) na nb' cx cy' cz' nx ny' nz' vt hit

-- Keep the translated matrix opaque when comparing two slot maps.
attribute [local irreducible] Force.tr

private theorem destinationMap (f : Fin 12 → Fin n) :
    returnSite.map f = destination (f ∘ orderSlots) := rfl

private theorem applyLast {f : Fin 12 → Fin n} {y q b : Fin n}
    (o : Force.Preorder Γ (returnSite.map f)) (laws : Force.Laws Γ (returnSite.map f))
    (eqs : Force.Congruence Γ (returnSite.map f)) (dec : Force.Decisions Γ (returnSite.map f))
    (small : depth u ≤ 2^41) (nb : Pf Γ (number b) T)
    (cy : Pf Γ (checkAt y b) T) (cz : Pf Γ (checkAt (f 4) (f 11)) T)
    (ny : Pf Γ (named (returnSite.map f) y) T) (nz : Pf Γ (named (returnSite.map f) (f 4)) T)
    (v : Pf Γ (Force.valid (returnSite.map f) q) T)
    (answer : Pf Γ (tr (returnSite.map f) q (Fin.cases y (f ∘ inputName)) (@someNat 2 u)) (2^252)) :
    Pf Γ (rename f (rename orderSlots (bothNat (checked u)))) (2^252+544) := by
  rw [Line.rename_comp]
  rw [destinationMap] at o laws eqs dec ny nz v answer
  generalize he : (Fin.cases y (f ∘ inputName) : Fin 2 → Fin n) = τ at answer
  have h0 : y = τ 0 := by rw [← he]; rfl
  have h1 : f 4 = τ 1 := by rw [← he]; rfl
  have h3 : f 11 = (f ∘ orderSlots) 3 := rfl
  rw [h0] at cy ny
  rw [h1] at cz nz
  rw [h3] at cz
  exact decideLast (Γ:=Γ) (u:=u) (σ:=f ∘ orderSlots) (τ:=τ) (b:=b) (q:=q) o laws eqs dec
    (small.trans (by decide)) nb cy cz ny nz v answer

/-- Two decisions preserve the checked input and the first decided name. -/
theorem decideTwice {Γ : List (HF.Formula 12)} (inc : ∀ v ∈ context Ω, v ∈ Γ)
    (o : Force.Preorder Γ returnSite)
    (laws : Force.Laws Γ returnSite)
    (eqs : Force.Congruence Γ returnSite)
    (dec : Force.Decisions Γ returnSite)
    (small : depth u ≤ 2^41) (h : Deriv (context Ω) (forced u) 0 0) :
    Pf Γ (rename orderSlots (bothNat (checked u))) (2^252+800) := by
  obtain ⟨_,c,live⟩ := data Ω
  have initial : Pf Γ (Force.valid returnSite 0) T :=
    ((valid Ω).weaken inc).enlarge (by decide) (by decide)
  have z : Pf Γ (named returnSite 4) T := pad (live.weaken inc) (by decide)
  have inputCheck : Pf Γ (checkAt 4 11) T := pad (c.weaken inc) (by decide)
  have bound : depth (someNat u) ≤ 2^244 := by
    have := stepDepth u
    omega
  have cheap := packageRoom orderSlots (small.trans (by decide))
  rw [asTest] at h
  have start : Pf Γ (tr returnSite 0 inputName (@someNat 1 (@someNat 2 u))) 0 :=
    (h.weaken inc).enlarge (Nat.zero_le K) le_rfl
  refine pad (d:=max (max 0 (2^252+544)) (2^248) + 256) ?_ (by decide)
  have step := Force.decideSomeNat (r:=1) (n:=12) (u:=@someNat 2 u) (σ:=inputName)
    (w:=returnSite) (p:=0) (Γ:=Γ) (goal:=rename orderSlots (bothNat (checked u)))
    (d:=2^252+544) (e:=0) o laws eqs dec initial (firstNames z) bound cheap start
  apply step
  intro m Δ f i b y q nb cy ny v first
  have input' := checkMap i inputCheck
  have old := carry i z
  exact applyLast (Γ:=Δ) (u:=u) (f:=f) (b:=b) (q:=q) (y:=y)
    (o.map i) (laws.map i) (eqs.map i) (dec.map i) small nb cy input' ny old v first

private theorem outputAux {Γ : List (HF.Formula 12)} (inc : ∀ v ∈ context Ω, v ∈ Γ)
    (o : Force.Preorder Γ returnSite) (laws : Force.Laws Γ returnSite)
    (eqs : Force.Congruence Γ returnSite) (dec : Force.Decisions Γ returnSite)
    (reflect : reflectF MatrixEval.check ∈ Ω) :
    Pf Γ outputF (2^252+1067) := by
  have src := decideTwice inc o laws eqs dec matrixDepth (positive Ω)
  have b := threeAt (p:=reflectBody (matrix MatrixEval.check)) reflect
    (reflectDepth matrixBound)
  have law := (reflectNumbers b (data Ω).1 (numeric Ω)).weaken inc
  exact atInput (law.enlarge le_rfl (by decide : 76 ≤ 2^252+800)) src
    (checkedPrice matrixBound) (matrixPrice matrixBound)

/-- Both ground witnesses use the same one-name decision law. -/
theorem outputFromDecisions (o : Force.Preorder (context Ω) returnSite)
    (laws : Force.Laws (context Ω) returnSite)
    (eqs : Force.Congruence (context Ω) returnSite)
    (dec : Force.Decisions (context Ω) returnSite)
    (reflect : reflectF MatrixEval.check ∈ Ω) :
    Deriv (returning ++ raised Ω) outputF (2^256) (2^254) :=
  pad (outputAux (fun _ i => i) o laws eqs dec reflect) (by decide)

/-- The order formula is a projection of the actual return hypotheses.
The four forcing laws use that projection as an additional hypothesis. -/
theorem outputAtSite (o : Force.Preorder (Prepare.site :: context Ω) returnSite)
    (laws : Force.Laws (Prepare.site :: context Ω) returnSite)
    (eqs : Force.Congruence (Prepare.site :: context Ω) returnSite)
    (dec : Force.Decisions (Prepare.site :: context Ω) returnSite)
    (reflect : reflectF MatrixEval.check ∈ Ω) :
    Deriv (returning ++ raised Ω) outputF (2^256) (2^254) := by
  have inc : ∀ v ∈ context Ω, v ∈ Prepare.site :: context Ω :=
    fun _ i => .tail _ i
  have a := outputAux inc o laws eqs dec reflect
  have site : Pf (context Ω) Prepare.site 24 := (data Ω).1
  exact pad (a.inlineProof site) (by decide)

end Q5Bounds.Frontend.SetProof.Search
end
