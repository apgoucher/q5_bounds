import Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnitPair
import Q5Bounds.Q5.Lower.Frontend.CodeDecoderParseSetup

/-! # Address choices and a strict bound for the decoder

Open one empty number and three successive numerical pairs. The
trace retains the individual graph rows, so it works with either
slot map used by the path formulas. A successor witnesses the strict
address bound by self-membership of the predecessor. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Values
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_num
  Line.rename_plus Line.rename_prod Line.rename_pair Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open AddSeed
open AddAdvance (induct)
open Iteration (starts closed existsNext zeroMem stepMem)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {x y z i j X B u v w : Fin n} {P : HF.Formula 2}

open Source.Forcing.Arithmetic.Test.Definable (addr Formula Term)
open Source.Forcing (Decoder)
open private Path.boundMap Path.boundSize Path.takeBound Path.outputMap
  from Q5Bounds.Q5.Lower.Frontend.CodeDecoderReachOpen

variable {r c o M : Fin n}

def Address (Γ : List (HF.Formula n)) (r o c : Fin n) : Prop :=
  Pf Γ (empty o) 24 ∧ Pf Γ (number o) 24 ∧ Pf Γ (number c) 24 ∧
  ∃ a b, Pf Γ (rel pair o o a) 24 ∧ Pf Γ (rel pair r a b) 24 ∧ Pf Γ (rel pair o b c) 24

theorem Address.map (a : Address Γ r o c) (i : Force.extend f Γ Δ) :
    Address Δ (f r) (f o) (f c) := by
  obtain ⟨e,no,nc,u,v,g,h,t⟩ := a
  exact ⟨carry i e,num i no,num i nc,f u,f v,relMap i g,relMap i h,relMap i t⟩

theorem Address.trace {l : Nat} (ρ : Fin l → Fin n) (i : Fin l)
    (a : Address Γ (ρ i) o c) (E : Env Γ) :
    Trace Γ ρ K 512 (addr i) c := by
  obtain ⟨e,_,_,u,v,g,h,t⟩ := a
  rw [asPair] at g h t
  have z : Trace Γ ρ K 512 (.lit 0) o := .lit 0 (by rw [numeralF]; exact pad e (by decide))
  have x : Trace Γ ρ K 512 (.var i) (ρ i) := .var i (pad (E.refl _) (by decide))
  exact .pair z (.pair x (.pair z z (pad g (by decide))) (pad h (by decide))) (pad t (by decide))

theorem Data.address (a : Data Γ) (nr : Pf Γ (number r) 512)
    (small : depth p ≤ 4000)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ {o c : Fin m}, Address Δ (f r) o c → Pf Δ (rename f p) 4096) :
    Pf Γ p 4288 := by
  apply pickZero (e:=4240) a small
  intro m Δ f i o no e
  have t := (a.map i).pairAt (pad no (by decide)) (pad no (by decide))
  apply pick (e:=4192) pairSize t (by rw [depth_rename]; exact small)
  intro k Θ g j x nx q
  have ij := Force.comp i j
  have u := (a.map ij).pairAt (num ij nr) (pad nx (by decide))
  apply pick (e:=4144) pairSize u (by simp only [depth_rename]; exact small)
  intro l Λ h b y ny w
  have jb := Force.comp j b
  have v := (a.map (Force.comp i jb)).pairAt (pad (num jb no) (by decide)) (pad ny (by decide))
  apply pick (e:=4096) pairSize v (by simp only [depth_rename]; exact small)
  intro m' Ξ t s c nc z
  have js := Force.comp jb s
  have em := carry js e
  have oz := num js no
  have base := relMap (Force.comp b s) q
  have mid := relMap s w
  have addr : Address Ξ (t (h (g (f r)))) (t (h (g o))) c :=
    ⟨em,oz,nc,t (h x),t y,base,mid,z⟩
  simp only [Line.rename_comp]
  have ik := Force.comp i js
  have goal := use ik addr
  exact goal

def boundAt (r : Fin n) := ex (andF (number 0) (Path.bound r.succ 0))

theorem renBoundAt (f : Fin n → Fin m) (r : Fin n) :
    rename f (boundAt r) = boundAt (f r) := by
  rw [boundAt,Line.rename_ex,Line.rename_and,Line.rename_number,Path.boundMap,boundAt]
  rfl

theorem boundAtSize (r : Fin n) : depth (boundAt r) ≤ 2200 := by
  have t := depth_rename (fun _ => r) (boundAt (0 : Fin 1))
  rw [renBoundAt] at t
  apply t.le.trans
  have a := Path.boundSize
  change depth (ex Path.takeBound) ≤ 2200
  rw [depth_ex]
  omega

private theorem boundWitness (E : Env Γ) (b : Address Γ r o c)
    (nz : Pf Γ (number z) 24) (s : Pf Γ (successor c z) 24) :
    Pf Γ (boundAt r) 836 := by
  let ρ := two r z
  have x := Address.trace ρ 0 b E
  have y : Trace Γ ρ K 512 (.var 1) z := .var 1 (pad (E.refl z) (by decide))
  have t : Build Γ (Path.bound r z) K 800 :=
    x.less y (AddAdvance.selfMember E (pad s (by decide)))
  have u : Build Γ (boundAt r) K 836 := by
    apply Build.one (d:=824) z
    rw [Line.rename_and,Line.rename_number,Path.boundMap]
    exact (done nz).and t
  exact u (fit ((boundAtSize r).trans (by decide)))

theorem Data.bound (a : Data Γ) (nr : Pf Γ (number r) 512) :
    Pf Γ (boundAt r) 4288 := by
  apply a.address nr ((boundAtSize r).trans (by decide))
  intro m Δ f i o c b
  rw [renBoundAt]
  apply pickSucc (e:=4048) (a.map i) (pad b.2.2.1 (by decide))
    ((boundAtSize _).trans (by decide))
  intro k Λ g t v nv s
  rw [renBoundAt]
  exact pad (boundWitness ((a.map i).map t).basis.env (b.map t) nv s) (by decide)

theorem Data.limit (a : Data Γ) : Pf Γ (Order.closed n Path.limit) 4294 := by
  let p := number (0 : Fin (n+1))
  have b := (a.map (bind Γ p)).bound (r:=0) (get List.mem_cons_self)
  change Pf Γ (rename Fin.elim0 (.all (.imp (number 0) (boundAt 0)))) 4294
  rw [rename,rename,Line.rename_number,renBoundAt]
  apply b.impI.allI.enlarge _ le_rfl
  have s := boundAtSize (0 : Fin (n+1))
  change max (max K (price (p.imp (boundAt 0)))) (price (.all (p.imp (boundAt 0)))) ≤ K
  simp only [p,price,depth,AddAdvance.numDepth,K,GroundMatrix.Terms.Addition.cap]
  omega

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Values
end
