import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicFunding

/-! # Unary proof rows

The tags for universal introduction and weakening carry their child
directly. The substitution tag carries the substitution paired with the
child. In each case the two inner pairs of the child encode its formula.
Only the transfer of truth between assignments depends on that formula.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf ap get extra pad carry raise room fit bind)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_pair
  Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open DecoderArithmetic (components unpair Closed)
open Prepared (telescope shiftSlots)
open Definable (pairAt reach head follows)
open Recognize (site shape child oneChild)
open Children (answer)
open MP (numMap)
open Row.Rejection (lookupLaws)
open MP.Witness (link fork into parts pairMap headAt)
open MP.Witness.Reach (Base Pull)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q : HF.Formula n} {a b c i j x y z t h k v l r : Fin n}
  {ρ : Fin 17 → Fin n} {tag : Fin 17}

open private Input.liftClosed from Q5Bounds.Q5.Lower.Frontend.CodeRowInputStep
open private DecoderArithmetic.eliminate DecoderArithmetic.Closed.map
  from Q5Bounds.Q5.Lower.Frontend.CodeDecoderArithmeticSplit
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
open Q5Bounds.Choice.SetForcing

abbrev branch (tag : Fin 17) := HF.Formula.eq 5 tag :: Rejection.tableOf Rejection.registered
abbrev initial (tag : Fin 17) := Order.closed 17 NumberSetup.seed :: branch tag
abbrev Ξ := Rejection.rowOf Rejection.registered

theorem paySeed {p : HF.Formula 17} (h : Pf (initial tag) p d) : Pf (branch tag) p (288+d) :=
  h.inlineProof (extra _ (Input.seedFromBook (f:=Atomic.five (site 1) (site 2)
    (site 3) (site 4) (site 5)) (Rejection.atRow Ξ).valid))

theorem data (tag : Fin 17) : Base (initial tag) ∧ Closed (initial tag) unpair := by
  have k : Force.extend id Rejection.seeded (initial tag) := by
    intro p h
    rw [renameId]
    rcases List.mem_cons.mp h with rfl | i
    · exact List.mem_cons_self
    exact .tail _ (.tail _ (Rejection.keepTable _ i))
  exact ⟨Rejection.lookupBase.map k, DecoderArithmetic.Closed.map Rejection.lookupData.2 k⟩

def target (ρ : Fin 17 → Fin n) := rename ρ (oneChild site 10 9 8 7)
theorem size (ρ : Fin 17 → Fin n) : depth (target ρ) ≤ 1000 := by
  rw [target,depth_rename]
  exact (Recognize.shiftMap site 10 9 8 7).input.trans (by decide)

theorem peel (ρ : Fin 17 → Fin n) (a : Closed Γ unpair) (h : Pf Γ (number z) 512)
    (t : Pf (fork Γ z) (target (shiftSlots n 2 ∘ ρ)) (2^244+d)) :
    Pf Γ (target ρ) (2^244+(d+99)) := by
  have l := DecoderArithmetic.eliminate (u:=ex (ex (components 1 0 2))) a
    (by decide +kernel) (pad h (by decide))
  rw [Line.rename_ex,Line.rename_ex,components,Line.rename_and,Line.rename_number,
    Line.rename_and,Line.rename_number,Line.rename_pair] at l
  let g := shiftSlots n 2
  let u := components (1 : Fin (n+2)) 0 (g z)
  have m : Pf Γ (telescope n 2 u) (2^244+3) := l
  have c : Pf (fork Γ z) (rename g (target ρ)) (2^244+d) := by
    rwa [target,Line.rename_comp]
  have b : price (telescope n 2 u)+64 ≤ Strong.K := by
    change price (DecoderArithmetic.Unpair.hit z)+64 ≤ Strong.K
    rw [price,DecoderArithmetic.Unpair.hitDepth]
    decide
  exact pad (Prepared.openBlock m c b (room ((size ρ).trans (by decide)))) (by omega)

def transfer (ρ : Fin 17 → Fin n) (b τ : Fin n) :=
  andF (.mem τ (ρ 8)) ((answer (ρ ∘ site) b τ).imp (answer (ρ ∘ site) (ρ 10) (ρ 9)))

def assignment (ρ : Fin 17 → Fin n) (b : Fin n) :=
  ex (transfer (Fin.succ ∘ ρ) b.succ 0)

theorem transferSize (ρ : Fin 17 → Fin n) (b τ : Fin n) : depth (transfer ρ b τ) ≤ 950 := by
  have r := Children.answerDepth (ρ ∘ site) b τ
  have s := Children.answerDepth (ρ ∘ site) (ρ 10) (ρ 9)
  simp only [transfer,depth_and,depth]
  omega

theorem renameChild (f : Fin n → Fin m) (s : Fin 6 → Fin n) (v y b : Fin n) :
    rename f (child s v y b) = child (f ∘ s) (f v) (f y) (f b) := by
  simp only [Recognize.child,Line.rename_and,rename,Line.rename_number,Children.renamePairAt]
  rfl

theorem renameAnswer (f : Fin n → Fin m) (s : Fin 6 → Fin n) (b τ : Fin n) :
    rename f (answer s b τ) = answer (f ∘ s) (f b) (f τ) := by
  simp only [Children.answer,Line.rename_comp,Decoder.four_map]
  rfl

private theorem deliver (ch : Pf Γ (child (ρ ∘ site) (ρ 7) y b) (2^242))
    (a : Pf Γ (transfer ρ b x) 0) : Pf Γ (target ρ) (2^242+60) := by
  let w := Recognize.shiftFacts (Children.up 3 ∘ site) (Children.up 3 10)
    (Children.up 3 9) (Children.up 3 8) (Children.up 3 7) (2 : Fin 20) 1 0
  let f : Fin 20 → Fin n := Fin.cases x (Fin.cases b (Fin.cases y ρ))
  have h : depth (telescope 17 3 w) ≤ 1000 := by
    have t := size (id : Fin 17 → Fin 17)
    rw [target,depth_rename] at t
    exact t
  have s : price (rename f w) ≤ Strong.K := fit (by
    rw [depth_rename]
    rw [Prepared.telescopeDepth] at h
    omega)
  have z : Pf Γ (rename f w) (2^242+24) := by
    simp only [w,Recognize.shiftFacts,Line.rename_and,renameChild,renameAnswer,rename] at s ⊢
    exact ch.andI a s
  exact Prepared.closeBlock (r:=17) (m:=3) (u:=w) (f:=f) z (fit (h.trans (by decide)))

theorem assemble (ch : Pf Γ (child (ρ ∘ site) (ρ 7) y b) (2^242))
    (a : Pf Γ (assignment ρ b) (2^244)) : Pf Γ (target ρ) (2^244+48) := by
  let P := transfer (Fin.succ ∘ ρ) b.succ 0
  have c := Strong.raise P ch
  rw [renameChild] at c
  have d := deliver (ρ:=Fin.succ ∘ ρ) (x:=0) c (get List.mem_cons_self)
  have h : depth (assignment ρ b) ≤ 4000 := by
    rw [assignment,depth_ex]
    have t := transferSize (Fin.succ ∘ ρ) b.succ 0
    omega
  refine a.exE (p:=P) (e:=2^242+60) (q:=target ρ) ?_ (room h) (room ((size ρ).trans (by decide)))
  rw [target,Line.rename_comp]
  exact d

end Q5Bounds.Frontend.SetProof.Row.Unary
end
