import Q5Bounds.Q5.Lower.Frontend.CodeRowTableEmit
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryCompressed

/-! # Emitting the auxiliary rows of the unary comparison table

A row of kind 2, 3 or 4 is present for any arguments inside the
radius. Pick the numerical label within the proof, then use the
same address calculation and bounded quotient as for kinds 0 and 1.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open AddSeed (Pf pad get extra)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open MatrixEval (E P)
open Item1SchemaChallenge (sig)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (Mod Div)
open Trail (Fits Stage)
open Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open Alignment (Address)
open private Line.rename_num Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {C : SortContext sig} {n m d e j : Nat} {Γ : List (HF.Formula n)}
  {t : Stage C m} {f : Fin m → Fin n}
  {x y z a r i h w v M q l L c b u s B o : Fin n} {Q : HF.Formula n}
  {α β γ : E}

variable {R : Fin n} {r' : Nat} {Δ : List (HF.Formula r')} {g : Fin n → Fin r'}

open Row.Unary.Alignment.Finite (Compressed)
open private atZero from Q5Bounds.Q5.Lower.Frontend.CodeRowTableUnit
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

theorem chooseLabel (A : Base Γ) (hj : j ≤ 31) (sq : depth Q ≤ 2^245)
    (body : ∀ {r : Nat} {Δ : List (HF.Formula r)} {g : Fin n → Fin r},
      Force.extend g Γ Δ → ∀ h, Pf Δ (number h) 0 → Pf Δ (numeralF h j) 0 →
        Strong.Pf Δ (rename g Q) d) : Strong.Pf Γ Q (d+1500*j+1000) := by
  induction j generalizing n d with
  | zero =>
    refine Strong.pad (atZero (d:=d) A sq ?_) (by omega)
    intro Δ e nz z
    exact body e 0 nz (by rw [numeralF]; exact z)
  | succ j ih =>
    refine Strong.pad (ih (d:=d+1060) A (by omega) sq ?_) (by omega)
    intro r Δ g e h nh tag
    refine Trail.nextNumber (d:=d+60) (A.map e) nh (by rw [depth_rename]; exact sq) ?_
    intro m Θ k w y ny sy
    have u := Values.carry w tag
    rw [Line.rename_num] at u
    have num : Pf Θ (numeralF y (j+1)) 60 := by
      have b : Build Θ (numeralF y (j+1)) AddSeed.K 60 := by
        rw [numeralF]
        apply Build.one (d:=48) (k h)
        rw [Line.rename_and,Line.rename_num]
        exact (DecoderArithmetic.done u).and (DecoderArithmetic.done (pad sy (by decide : 0 ≤ 24)))
      exact b (Values.fit ((literalSizeAll ..).trans (by omega)))
    let T := numeralF y (j+1)
    have l := Force.addContext Θ T
    have m' := Force.comp (Force.comp e w) l
    rw [Line.rename_comp]
    exact Strong.pad ((body (g:=k ∘ g) m' y (extra T ny) (get List.mem_cons_self)).inlineProof
      (num.enlarge (by decide) le_rfl)) (by omega)

variable {U T D N : Fin n} {head : Bool}

theorem Output.extra (a₀ : Output Γ t f L R l M c v) (lo : 2 ≤ j) (hi : j ≤ 4)
    (az : Tree Γ t.slots f t.reg α z 3) (aa : Tree Γ t.slots f t.reg β a 3)
    (ab : Tree Γ t.slots f t.reg γ b 3)
    (fz : avoids 11 α) (fa : avoids 11 β) (fb : avoids 11 γ)
    (lz : Strong.Pf Γ (.mem z R) (2^231+2^225)) (la : Strong.Pf Γ (.mem a R) (2^231+2^225))
    (lb : Strong.Pf Γ (.mem b R) (2^231+2^225))
    (ctx : MP.Context Γ U) (data : Compressed Γ head U T D N l M v) :
    Fits Γ (t.view f (MatrixEval.Table.row j α β γ)) (2^231+2^229) := by
  intro size
  refine Strong.pad (chooseLabel (j:=j) (d:=2^231+2^225+2^224+17000) a₀.A (by omega) size ?_)
    (by omega)
  intro r Δ g e h nh tag
  have emit : Issue Δ j (g z) (g a) (g b) h (g l) (g M) (g v) (2^226+200) := by
    intro _ _ _ i _ _ _ _ _ _ address md lt
    have ext := Force.comp e i
    exact (data.map ext).extra address lo hi (ctx.map ext) md lt
  rw [Stage.view,Line.rename_comp]
  have out := (a₀.map e).write (by omega : j < 31) (pad nh (by decide)) (pad tag (by decide))
    (az.map e) (aa.map e) (ab.map e) fz fa fb
    (Strong.carry e lz) (Strong.carry e la) (Strong.carry e lb) emit
  exact Strong.pad (out (by rw [Stage.view,depth_rename] at size ⊢; exact size)) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
