import Q5Bounds.Q5.Lower.Frontend.CodeSearchForwardNext
import Q5Bounds.Q5.Lower.Frontend.CodeSearchGroundAt

/-! # Recovering the last ground step of a numerical graph

Choose a last output by totality of successor or addition. The ordinary
advance constructs a graph with that output. Ground uniqueness compares
it to the supplied graph. Substituting equals in the last edge and
discharging the existential yields the edge with the requested output.
No intermediate graph is selected from the given forcing assertion. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force Decide
open DecoderArithmetic.Values (rel renRel)
open private Line.rename_number from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p a b c x y z : Fin n} {R : HF.Formula 3}
attribute [local irreducible] checkAt Force.tr rel

open DecoderArithmetic.Values (Data value valueSize closedMap)
variable {G : HF.Formula 3} {i v t : Fin n}

def LastTotal (G : HF.Formula 3) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {v a : Fin n}, Data Γ →
    AddSeed.Pf Γ (number v) 512 → AddSeed.Pf Γ (number a) 512 →
    AddSeed.Pf Γ (value G v a) 3000

def GroundStep (R G : HF.Formula 3) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {a i v b t : Fin n}, Data Γ →
    AddSeed.Pf Γ (rel R a i v) 24 → AddSeed.Pf Γ (VonNeumannArithmetic.successor i b) 24 →
    AddSeed.Pf Γ (rel G v a t) 24 → AddSeed.Pf Γ (rel R a b t) 2000

private theorem changeValue (E : Order.EqEnv Γ) (s : depth G ≤ 200)
    (eq : Pf Γ (.eq t c) (T+2)) (step : AddSeed.Pf Γ (rel G v a t) 24) :
    Pf Γ (rel G v a c) (T+3000) := by
  have e : ∀ j, Pf Γ (.eq (three v a t j) (three v a c j)) (T+2) :=
    Fin.cases (pad (E.refl v) (by decide))
      (Fin.cases (pad (E.refl a) (by decide)) (Fin.cases eq fun j => j.elim0))
  have u := E.substitute G (s.trans (by decide)) (three v a t) (three v a c) e
  have g : Pf Γ (rename (three v a t) G) 24 := by
    rw [rel] at step
    exact step.enlarge (by decide) le_rfl
  rw [rel]
  exact pad (ap u g) (by omega)

private theorem identify (r : Data Γ) (h : Order.closed n (RawSeparate.sepF Iteration.P) ∈ Γ)
    (s : depth R ≤ 200) (k : depth G ≤ 200) (l : d ≤ 10000)
    (unique : AddSeed.Pf Iteration.assumptions (allUnique R) d)
    (advance : GroundStep R G)
    (old : AddSeed.Pf Γ (rel R a i v) 24) (index : AddSeed.Pf Γ (VonNeumannArithmetic.successor i b) 24)
    (result : Pf Γ (rel R a b c) T) (step : AddSeed.Pf Γ (rel G v a t) 24) :
    Pf Γ (rel G v a c) (T+3000) := by
  have u := advance r old index step
  have next : Pf Γ (rel R a b t) 2000 := u.enlarge (by decide) le_rfl
  have eq := commonValue ⟨r.basis.env, r.seed, h⟩ s unique next result
  exact changeValue r.basis.env.toEqEnv k (pad eq (by unfold T; omega)) step

private theorem chooseLast (r : Data Γ) (h : Order.closed n (RawSeparate.sepF Iteration.P) ∈ Γ)
    (s : depth R ≤ 200) (k : depth G ≤ 200) (l : d ≤ 10000)
    (unique : AddSeed.Pf Iteration.assumptions (allUnique R) d)
    (advance : GroundStep R G)
    (old : AddSeed.Pf Γ (rel R a i v) 24) (index : AddSeed.Pf Γ (VonNeumannArithmetic.successor i b) 24)
    (result : Pf Γ (rel R a b c) T) (last : AddSeed.Pf Γ (value G v a) 3000) :
    Pf Γ (rel G v a c) (T+3048) := by
  let B := andF (number 0) (rel G v.succ a.succ 0)
  let D := B :: Γ.map (rename Fin.succ)
  have j : Force.extend Fin.succ Γ D := Atoms.Mem.bind
  have b₀ := valueSize k v a
  change depth (ex B) ≤ 220 at b₀
  rw [depth_ex] at b₀
  have size : price B ≤ AddSeed.K := by
    unfold price AddSeed.K GroundMatrix.Terms.Addition.cap
    omega
  have old' := DecoderArithmetic.Values.relMap j old
  have index' := DecoderArithmetic.Values.succMap j index
  have result' := mapRel j result
  have step : AddSeed.Pf D B 0 := AddSeed.get List.mem_cons_self
  have out := identify (r.map j) (closedMap j h) s k l unique advance old' index' result'
    (step.right size)
  have g : Pf Γ (ex B) 3000 := last.enlarge (by decide) le_rfl
  apply pad (g.exE (e:=T+3000) (q:=rel G v a c) ?_ ?_ ?_) (by decide)
  · rw [renRel]
    exact out
  · rw [price,depth_ex]; unfold K; omega
  · rw [price,rel,depth_rename]; unfold K; omega

theorem peelOfStep (r : Data Γ) (h : Order.closed n (RawSeparate.sepF Iteration.P) ∈ Γ)
    (s : depth R ≤ 200) (k : depth G ≤ 200)
    (unique : AddSeed.Pf Iteration.assumptions (allUnique R) d) (l : d ≤ 10000)
    (total : LastTotal G) (advance : GroundStep R G) : Peel Γ R G := by
  intro m Δ f j a i b v c na nv old index result
  let D := rel R a i v :: VonNeumannArithmetic.successor i b :: number v :: number a :: Δ
  have m₀ : Force.extend id Δ D :=
    Atoms.EqLogic.keep fun _ z => .tail _ (.tail _ (.tail _ (.tail _ z)))
  have e := Force.comp j m₀
  have k₀ := r.map e
  have t : AddSeed.Pf D (value G v a) 3000 := total k₀
    (AddSeed.get (.tail _ (.tail _ List.mem_cons_self)))
    (AddSeed.get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have g : Pf D (rel R a b c) T := mapRel m₀ result
  have out := chooseLast (i:=i) k₀ (closedMap e h) s k l unique advance
    (AddSeed.get List.mem_cons_self) (AddSeed.get (.tail _ List.mem_cons_self)) g t
  apply pad (out.supplyAll (e:=T) le_rfl ?_) (by decide)
  intro z hz
  simp only [D,List.mem_cons] at hz
  rcases hz with rfl | rfl | rfl | rfl | hz
  · exact pad old (by decide)
  · exact pad index (by decide)
  · exact nv
  · exact na
  · exact get hz

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
end
