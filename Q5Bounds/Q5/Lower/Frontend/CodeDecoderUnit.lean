import Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnitLimit

/-! # The path modulus times one has a numerical output

Use the same empty slot as in the address. A successor gives the
quotient one. Take the successor of the address, multiply by M,
take a successor again and multiply by the quotient. The final
product output itself is the witness for d. This argument requires
totality and never uses uniqueness of either arithmetic graph. -/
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
open private Path.outputMap from Q5Bounds.Q5.Lower.Frontend.CodeDecoderReachOpen

variable {r c o M t a b : Fin n}

def result (r M : Fin n) := ex (andF (number 0) (Path.output r.succ M.succ 0))

theorem renResult (f : Fin n → Fin m) (r M : Fin n) :
    rename f (result r M) = result (f r) (f M) := by
  rw [result,Line.rename_ex,Line.rename_and,Line.rename_number,Path.outputMap,result]
  rfl

theorem outputSize (r M z : Fin n) : depth (Path.output r M z) ≤ 2060 := by
  have h := depth_rename (Decoder.four z M z r) (Path.output 3 1 0)
  rw [Path.outputMap] at h
  exact h.le.trans Path.outputSize

theorem resultSize (r M : Fin n) : depth (result r M) ≤ 2200 := by
  have h := outputSize r.succ M.succ 0
  rw [result,depth_ex,depth_and,AddAdvance.numDepth]
  omega

private theorem short (r M : Fin n) : depth (result r M) ≤ 4000 :=
  (resultSize r M).trans (by decide)

private theorem equation (E : Env Γ) (B : Address Γ r o c)
    (cs : Pf Γ (successor c a) 24)
    (mul : Pf Γ (rel symbols.mul M a b) 24)
    (ms : Pf Γ (successor b t) 24)
    (out : Pf Γ (rel symbols.mul t y z) 24) :
    Build Γ (Path.product y r M z) K 980 := by
  let ρ := Decoder.four y r M z
  have address := Address.trace ρ 1 B E
  have scale : Trace Γ ρ K 512 (.var 2) M := .var 2 (pad (E.refl M) (by decide))
  have quotient : Trace Γ ρ K 512 (.var 0) y := .var 0 (pad (E.refl y) (by decide))
  have answer : Trace Γ ρ K 512 (.var 3) z := .var 3 (pad (E.refl z) (by decide))
  have x : Trace Γ ρ K 512 (.succ (addr 1)) a := .succ address (pad cs (by decide))
  have v : Trace Γ ρ K 512 (.mul (.var 2) (.succ (addr 1))) b := .mul scale x (pad mul (by decide))
  have w : Trace Γ ρ K 512 (.succ (.mul (.var 2) (.succ (addr 1)))) t :=
    .succ v (pad ms (by decide))
  have l : Trace Γ ρ K 512 (.mul (.succ (.mul (.var 2) (.succ (addr 1)))) (.var 0)) z :=
    .mul w quotient (pad out (by decide))
  exact l.equal answer

private theorem witness (E : Env Γ) (B : Address Γ r o c)
    (one : Pf Γ (successor o y) 24) (ny : Pf Γ (number y) 24)
    (cs : Pf Γ (successor c a) 24) (mul : Pf Γ (rel symbols.mul M a b) 24)
    (ms : Pf Γ (successor b t) 24) (nz : Pf Γ (number z) 24)
    (out : Pf Γ (rel symbols.mul t y z) 24) : Pf Γ (result r M) 1076 := by
  have lit : Pf Γ (numeralF y 1) 60 := by
    rw [numeralF,numeralF]
    exact Deriv.exI o (B.1.andI one (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  have eq := equation E B cs mul ms out
  have hit : Build Γ (Path.output r M z) K 1040 := by
    apply Build.one (d:=1028) y
    rw [Line.rename_and,Line.rename_num,Path.factor,Line.rename_and,Line.rename_number,
      Path.product,Children.renameFormula,Decoder.four_map]
    exact (done lit).and ((done ny).and eq)
  have give : Build Γ (result r M) K 1076 := by
    apply Build.one (d:=1064) z
    rw [Line.rename_and,Line.rename_number,Path.outputMap]
    exact (done nz).and hit
  exact give (fit (short r M))

private theorem modulus (A : Data Γ) (B : Address Γ r o c) (nM : Pf Γ (number M) 512) :
    Pf Γ (result r M) 4096 := by
  apply pickSucc (e:=4048) A (pad B.2.1 (by decide)) (short _ _)
  intro m Δ f i y ny one
  rw [renResult]
  apply pickSucc (e:=4000) (A.map i) (pad (num i B.2.2.1) (by decide)) (short _ _)
  intro l Θ g j v nv cs
  rw [renResult]
  have ij := Force.comp i j
  have a := (A.map ij).mulAt (num ij nM) (pad nv (by decide))
  apply pick (e:=3952) mulSize a (short _ _)
  intro k Λ h u b nb mul
  rw [renResult]
  have k₀ := Force.comp ij u
  apply pickSucc (e:=3904) (A.map k₀) (pad nb (by decide)) (short _ _)
  intro q Ξ t s z nz ms
  rw [renResult]
  have k₁ := Force.comp k₀ s
  have j₁ := Force.comp (Force.comp j u) s
  have p := (A.map k₁).mulAt (pad nz (by decide)) (pad (num j₁ ny) (by decide))
  apply pick (e:=3856) mulSize p (short _ _)
  intro w Φ l' e d nd out
  rw [renResult]
  have k₂ := Force.comp k₁ e
  have j₂ := Force.comp j₁ e
  have u₂ := Force.comp (Force.comp u s) e
  have s₂ := Force.comp s e
  have co := succMap j₂ one
  have cn := num j₂ ny
  have cc := succMap u₂ cs
  have cm := relMap s₂ mul
  have cz := succMap e ms
  have hit := witness (A.map k₂).basis.env (B.map k₂) co cn cc cm cz nd out
  exact pad hit (by decide)

theorem Data.give (A : Data Γ) (nr : Pf Γ (number r) 512) (nM : Pf Γ (number M) 512) :
    Pf Γ (result r M) 4288 := by
  apply A.address nr (short _ _)
  intro m Δ f i o c B
  rw [renResult]
  exact modulus (A.map i) B (num i nM)

theorem Data.unit (A : Data Γ) : Pf Γ (Order.closed n Path.unit) 4300 := by
  let p := number (1 : Fin (n+2))
  let q := number (0 : Fin (n+2))
  let Ξ := q :: p :: (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have ext : Force.extend (Fin.succ ∘ Fin.succ) Γ Ξ := by
    intro u hu
    rw [← Line.rename_comp]
    exact .tail _ (.tail _ (List.mem_map_of_mem (List.mem_map_of_mem hu)))
  have b := (A.map ext).give (r:=1) (M:=0) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  change Pf Γ (rename Fin.elim0 (.all (.all (.imp (number 1) (.imp (number 0)
    (result 1 0)))))) 4300
  rw [rename,rename,rename,Line.rename_number,rename,Line.rename_number,renResult]
  apply b.impI.impI.allI.allI.enlarge _ le_rfl
  have s := resultSize (1 : Fin (n+2)) 0
  simp only [p,q,price,depth,AddAdvance.numDepth,K,GroundMatrix.Terms.Addition.cap]
  omega

theorem parseFromThree {Λ : List (HF.Formula 1)} (A : Data Λ)
    (sep : closedAtInput Unpair.separation ∈ Λ)
    (step : Pf Λ (closedAtInput Unpair.nextF) (2^224))
    (common : D (Prepared.inputs Λ) (closedAtInput Path.common) (2^243))
    (cancel : D (Prepared.inputs Λ) (closedAtInput Path.cancel) (2^243)) :
    D (Prepared.inputs Λ) (Prepared.telescope 1 3 Prepared.parsed) Prepared.stageCost := by
  have inc : ∀ u ∈ Λ, u ∈ Prepared.inputs Λ := fun _ h => .tail _ (.tail _ h)
  have facts : ∀ u ∈ Path.arithmetic, D (Prepared.inputs Λ) (rename Fin.elim0 u) (2^243) := by
    intro u h
    simp only [Path.arithmetic,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact (A.limit.weaken inc).enlarge (by decide) (by decide)
    · exact common
    · exact (A.unit.weaken inc).enlarge (by decide) (by decide)
    exact cancel
  exact Path.parseFromArithmetic facts (Unpair.forParser A.basis.env A.seed sep step)
    (((zero A).weaken inc).enlarge (by decide) (by decide))

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Values
end
