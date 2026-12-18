import Q5Bounds.Q5.Lower.Frontend.CodeRowTableWrite
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableLength
import Q5Bounds.Q5.Lower.Frontend.CodeRowReportReverse

/-! # Common register and capacity assumptions for positive tests

A client proving a semantic rule sees the actual address and the
corresponding modulus, with the strict length bound as a premise.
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

structure Output (Γ : List (HF.Formula n)) (t : Stage C m) (f : Fin m → Fin n)
    (L R l M c v : Fin n) : Prop where
  A : Base Γ
  lim : t.Limit f L
  len : Register t f 2 l
  val : Register t f 3 c
  factor : Register t f 4 M
  nlen : Pf Γ (number l) 512
  nfactor : Pf Γ (number M) 512
  nval : Pf Γ (number c) 512
  nlim : Pf Γ (number L) 512
  small : Trail.Small Γ L c (2^230)
  succ : Pf Γ (successor v c) 0
  capacity : Length Γ R l

theorem Output.map (a : Output Γ t f L R l M c v) (e : Force.extend g Γ Δ) :
    Output Δ t (g ∘ f) (g L) (g R) (g l) (g M) (g c) (g v) :=
  ⟨a.A.map e,a.lim.map g,a.len.map g,a.val.map g,a.factor.map g,Values.num e a.nlen,
    Values.num e a.nfactor,Values.num e a.nval,Values.num e a.nlim,a.small.map e,
    Values.succMap e a.succ,a.capacity.map e⟩

def Issue (Γ : List (HF.Formula n)) (j : Nat) (z a b h l M v : Fin n) (d : Nat) : Prop :=
  ∀ {m' : Nat} {Δ : List (HF.Formula m')} {g : Fin n → Fin m'},
    Force.extend g Γ Δ → ∀ i r w s u B, Address Δ j i (g z) (g a) (g b) (g h) r w →
    Mod Δ (g M) i s u B → Pf Δ (.mem i (g l)) 0 → Strong.Pf Δ (Div B (g v)) d

theorem Output.below (a : Output Γ t f L R l M c v) :
    Strong.Pf Γ (.mem c L) (2^230+2^220) := by
  have e := Force.addContext Γ (ltAt c L)
  have p := ltTo (x:=c) (y:=L) (a.A.map e).facts (get List.mem_cons_self)
  exact (p.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof a.small.lt

theorem Output.atIndexWide (a₀ : Output Γ t f L R l M c v) (hj : j < 31)
    (az : Tree Γ t.slots f t.reg α z 16) (aa : Tree Γ t.slots f t.reg β a 16)
    (ab : Tree Γ t.slots f t.reg γ b 16)
    (fz : avoids 11 α) (fa : avoids 11 β) (fb : avoids 11 γ)
    (lz : Strong.Pf Γ (.mem z R) d) (la : Strong.Pf Γ (.mem a R) d)
    (lb : Strong.Pf Γ (.mem b R) d)
    (addr : Address Γ j i z a b h r w) (md : Mod Γ M i s u B)
    (issue : Issue Γ j z a b h l M v e) :
    Fits Γ (t.view f (MatrixEval.Table.row j α β γ))
      (max (max d e) (2^230+2^226) + 2^224 + 600) := by
  intro size
  let C₀ := HF.Formula.mem c L
  let I := HF.Formula.mem i l
  have cap := a₀.capacity.bound a₀.A addr hj lz la lb
  have g : Force.extend id Γ (I::C₀::Γ) :=
    Force.comp (Force.addContext Γ C₀) (Force.addContext (C₀::Γ) I)
  have proof : Pf (I::C₀::Γ) I 0 := get List.mem_cons_self
  have y := issue g i r w s u B (addr.map g) (md.map g) proof
  have p := a₀.map g
  have out := writeWide p.A p.lim p.len p.val p.factor p.nlen p.nfactor p.nval p.nlim
    (get (.tail _ List.mem_cons_self)) p.succ (Nat.le_of_lt hj)
    (az.map g) (aa.map g) (ab.map g) fz fa fb (addr.map g) (md.map g) proof y size
  have active : Strong.Pf (C₀::Γ) (t.view f (MatrixEval.Table.row j α β γ))
      (max (max d e) (2^230+2^226) + 2^224 + 550) := by
    refine ((Strong.extra C₀ cap).cut out).enlarge ?_ (by omega)
    have sz : depth ((HF.Formula.mem i l).imp (t.view f (MatrixEval.Table.row j α β γ))) ≤
        2^245 + 4 := by rw [depth,depth]; omega
    exact max_le (max_le le_rfl (by change price ((HF.Formula.mem i l).imp (t.view f (MatrixEval.Table.row j α β γ))) ≤ Strong.K; unfold price Strong.K; omega)) le_rfl
  refine (a₀.below.cut active).enlarge ?_ (by omega)
  exact max_le (max_le le_rfl (by unfold price Strong.K; rw [depth,depth]; omega)) le_rfl

theorem Output.atIndex (a₀ : Output Γ t f L R l M c v) (hj : j < 31)
    (az : Tree Γ t.slots f t.reg α z 3) (aa : Tree Γ t.slots f t.reg β a 3)
    (ab : Tree Γ t.slots f t.reg γ b 3)
    (fz : avoids 11 α) (fa : avoids 11 β) (fb : avoids 11 γ)
    (lz : Strong.Pf Γ (.mem z R) d) (la : Strong.Pf Γ (.mem a R) d)
    (lb : Strong.Pf Γ (.mem b R) d)
    (addr : Address Γ j i z a b h r w) (md : Mod Γ M i s u B)
    (issue : Issue Γ j z a b h l M v e) :
    Fits Γ (t.view f (MatrixEval.Table.row j α β γ))
      (max (max d e) (2^230+2^226) + 2^224 + 600) :=
  a₀.atIndexWide hj (az.raise (by decide)) (aa.raise (by decide)) (ab.raise (by decide)) fz fa fb
    lz la lb addr md issue

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
