import Q5Bounds.Q5.Lower.Frontend.CodeRowTableOutput
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableSum
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingIndex

/-! # Emitting the compiled row under the actual comparison guard

Choose its three pair witnesses and evaluate its modulus under the
negation of the requested test. The client supplies just the semantic
decision at the resulting index under the length hypothesis.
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

private theorem numTree (p : Tree Γ t.slots f t.reg α z d) : Pf Γ (number z) 512 := by
  cases p with
  | reg _ n => exact n
  | lit n _ _ => exact n
  | binary n _ _ _ => exact n

theorem Output.writeWide (a₀ : Output Γ t f L R l M c v) (hj : j < 31)
    (nh : Pf Γ (number h) 512) (tag : Pf Γ (numeralF h j) 24)
    (az : Tree Γ t.slots f t.reg α z 16) (aa : Tree Γ t.slots f t.reg β a 16)
    (ab : Tree Γ t.slots f t.reg γ b 16)
    (fz : avoids 11 α) (fa : avoids 11 β) (fb : avoids 11 γ)
    (lz : Strong.Pf Γ (.mem z R) d) (la : Strong.Pf Γ (.mem a R) d)
    (lb : Strong.Pf Γ (.mem b R) d) (issue : Issue Γ j z a b h l M v e) :
    Fits Γ (t.view f (MatrixEval.Table.row j α β γ))
      (max (max d e) (2^230+2^226) + 2^224 + 17000) := by
  intro size
  let T := t.view f (MatrixEval.Table.row j α β γ)
  let N := T.imp .bot
  have i := Force.addContext Γ N
  let cost := max (max d e) (2^230+2^226) + 2^224
  suffices denied : Strong.Pf (N::Γ) .bot (cost + 16100) by
    apply denied.impI.classical.enlarge _ (by unfold cost; omega)
    change depth T ≤ 2^245 at size
    simp only [Strong.K,price,N,depth]
    omega
  refine Strong.pad (locate (d:=cost+601) (a₀.A.map i) (extra N a₀.nfactor)
    (extra N nh) (extra N tag) (extra N (numTree (t:=t) az)) (extra N (numTree (t:=t) aa))
    (extra N (numTree (t:=t) ab)) ?_) (by omega)
  intro r Δ k ext u₀ r' w' s' y B' address md
  have ext' : Force.extend k Γ Δ := Force.comp i ext
  have emit : Issue Δ j (k z) (k a) (k b) (k h) (k l) (k M) (k v) e := by
    intro _ _ _ a' i' u₁ w₁ s₁ y₁ B₁ q m₁ lt
    exact issue (Force.comp ext' a') i' u₁ w₁ s₁ y₁ B₁ q m₁ lt
  have p := (a₀.map ext').atIndexWide hj (az.map ext') (aa.map ext') (ab.map ext')
    fz fa fb (Strong.carry ext' lz) (Strong.carry ext' la) (Strong.carry ext' lb)
    address md emit
  have no := Strong.carry ext (Strong.get (Γ:=N::Γ) (p:=N) (d:=0) List.mem_cons_self)
  change Strong.Pf Δ (rename k ((t.view f (MatrixEval.Table.row j α β γ)).imp .bot)) 0 at no
  rw [rename,rename,Stage.view,Line.rename_comp] at no
  exact Strong.pad (Strong.ap no (p (by rw [Stage.view,depth_rename] at size ⊢; exact size)))
    (by unfold cost; omega)

theorem Output.write (a₀ : Output Γ t f L R l M c v) (hj : j < 31)
    (nh : Pf Γ (number h) 512) (tag : Pf Γ (numeralF h j) 24)
    (az : Tree Γ t.slots f t.reg α z 3) (aa : Tree Γ t.slots f t.reg β a 3)
    (ab : Tree Γ t.slots f t.reg γ b 3)
    (fz : avoids 11 α) (fa : avoids 11 β) (fb : avoids 11 γ)
    (lz : Strong.Pf Γ (.mem z R) d) (la : Strong.Pf Γ (.mem a R) d)
    (lb : Strong.Pf Γ (.mem b R) d) (issue : Issue Γ j z a b h l M v e) :
    Fits Γ (t.view f (MatrixEval.Table.row j α β γ))
      (max (max d e) (2^230+2^226) + 2^224 + 17000) :=
  a₀.writeWide hj nh tag (az.raise (by decide)) (aa.raise (by decide)) (ab.raise (by decide)) fz fa fb
    lz la lb issue

theorem Output.atSum (a₀ : Output Γ t f L R l M c v) (hj : j < 31)
    (nh : Pf Γ (number h) 512) (tag : Pf Γ (numeralF h j) 24)
    (az : Tree Γ t.slots f t.reg α z 3) (aa : Tree Γ t.slots f t.reg β a 3)
    (ab : Tree Γ t.slots f t.reg γ b 3)
    (fz : avoids 11 α) (fa : avoids 11 β) (fb : avoids 11 γ)
    (np : Pf Γ (number x) 512) (nu : Pf Γ (number y) 512) (nR : Pf Γ (number R) 512)
    (first : Pf Γ (plus z a x) 48) (last : Pf Γ (plus x b y) 48) (lt : Pf Γ (.mem y R) 48)
    (issue : Issue Γ j z a b h l M v e) :
    Fits Γ (t.view f (MatrixEval.Table.row j α β γ))
      (max e (2^230+2^226) + 2^224 + 17000) := by
  obtain ⟨lz,la,lb⟩ := separateSum a₀.A (numTree (t:=t) az) (numTree (t:=t) aa) np
    (numTree (t:=t) ab) nu nR first last lt
  exact (a₀.write (d:=2^225) hj nh tag az aa ab fz fa fb
    (lz.enlarge (by decide) le_rfl) (la.enlarge (by decide) le_rfl)
    (lb.enlarge (by decide) le_rfl) issue).pad (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
