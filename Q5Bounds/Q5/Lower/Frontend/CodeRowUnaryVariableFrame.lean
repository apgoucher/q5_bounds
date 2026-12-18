import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryVariableCode

/-! # Writing two tagged variables into a binder comparison table -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open MatrixEval (P E)
open Trail (Stage Fits)
open Calc (Tree avoids)
open Logic.Special.Counter (Output Issue contextAt remainingPrice chooseLabel)
open Source.Forcing.Arithmetic.Test (numeralF tagged)
open GraphKit (depth depth_rename)
open SetArithmetic (rename)
open MP.Witness.Reach (Base)
open Strong (Pf pad extra get)
open Recognize (site)
open private Line.rename_num Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e j : Nat} {Γ : List (HF.Formula n)}
  {B : SortContext sig} {t : Stage B m} {f : Fin m → Fin n}
  {Q : HF.Formula n} {z i k a b h N L R c v l M : Fin n} {α β : E}
  {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u}

open Row.Unary.Alignment (scanned scannedVariables scannedBothMap)
open Row.Unary.Alignment.Finite (Compressed)
open Logic (Paid)
open DecoderArithmetic.Values (num succMap)
variable {head : Bool} {r : Fin n}

structure VarFrame (Γ : List (HF.Formula n)) (head : Bool) (t : Stage B m)
    (f : Fin m → Fin n) (z i r : Fin n) : Prop where
  pos : Tree Γ t.slots f t.reg (.var 15) z 3
  arg : Tree Γ t.slots f t.reg (.var 16) i 1
  limit : Tree Γ t.slots f t.reg (.var 10) r 3
  num : Pf Γ (number i) 0
  record : ∃ ρ : Fin 17 → Fin n, ∃ L R l M C w c N,
    Force.extend ρ seeded Γ ∧ Paid Γ additional ∧
    Output Γ t f L R l M C w ∧ Tree Γ t.slots f t.reg (.var 14) R 3 ∧
    Compressed Γ head (ρ (site 2)) (ρ (site 4)) (ρ (site 3)) N l M w ∧
    Pf Γ (number c) 512 ∧ Pf Γ (successor c N) 0 ∧ r = (if head then N else c)

theorem VarFrame.map (F : VarFrame Γ head t f z i r) (e : Force.extend g Γ Δ) :
    VarFrame Δ head t (g ∘ f) (g z) (g i) (g r) := by
  obtain ⟨ρ,L,R,l,M,C,w,c,N,k,fees,out,rad,data,nc,next,arity⟩ := F.record
  exact ⟨F.pos.map e,F.arg.map e,F.limit.map e,MP.numMap e F.num,g ∘ ρ,g L,g R,g l,g M,g C,g w,g c,g N,
    Force.comp k e,fees.map e,out.map e,rad.map e,data.map e,MP.numMap e nc,
    Strong.carry e next,by rw [arity,apply_ite g]⟩

theorem VarFrame.base (F : VarFrame Γ head t f z i r) : Base Γ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,out,_⟩ := F.record
  exact out.A

/-- Semantic variable matching in the direction in which the source
code compares the two operands. The child arity and the parent arity
are available when choosing the semantic row. -/
def MatchVar (Γ : List (HF.Formula n)) (head : Bool) (r z a b : Fin n) :=
  ∀ U T D N c, Base Γ → Pf Γ (number c) 512 → Pf Γ (successor c N) 0 →
    r = (if head then N else c) → Pf Γ (scanned head false U T D N z a b) 4750

def varCost := 2^232 + 2^224 + 2^220 + 100000

theorem VarFrame.write (F : VarFrame Γ head t f z i r)
    (na : AddSeed.Pf Γ (number a) 0) (nb : AddSeed.Pf Γ (number b) 0)
    (ta : Pf Γ (tagged 1 a k) 0) {j' : Fin n} (tb : Pf Γ (tagged j b j') 0) (hj : j ≤ 1)
    (aa : Tree Γ t.slots f t.reg α a 3) (bb : Tree Γ t.slots f t.reg β b 3)
    (fa : avoids 11 α) (fb : avoids 11 β)
    (sem : MatchVar Γ head r z a b) :
    Fits Γ (t.view f (Stage.Clause.hit 0 α β)) (varCost-30000) := by
  obtain ⟨ρ,L,R,l,M,C,w,c,N,scope,fees,out,rad,data,nc,next,arity⟩ := F.record
  have direct := sem (ρ (site 2)) (ρ (site 4)) (ρ (site 3)) N c out.A nc next arity
  have both := scannedVariables out.A (decoderGround.map scope)
    (fees.tests _ List.mem_cons_self) (Logic.Refl.terms scope)
    (na.enlarge (by decide) (by decide)) (nb.enlarge (by decide) (by decide))
    ta tb (by decide) hj direct
  intro size
  refine pad (chooseLabel (j:=0) (d:=2^232+12000+2^224+2^220) out.A
    (by decide) size ?_) (by unfold varCost;decide)
  intro u Δ g e h nh zero
  have issue : Issue Δ 0 (g z) (g a) (g b) h (g l) (g M) (g w) (2^232+12000) := by
    intro m Θ j ext idx v y s u B addr md il
    have eq := Strong.carry (Force.comp e ext) both
    rw [scannedBothMap] at eq
    exact pad ((data.map (Force.comp e ext)).write (form:=false) addr
      ((contextAt scope).map (Force.comp e ext)) md il eq) (by decide)
  have step := (out.map e).hit (j:=0) (by decide) (AddSeed.pad nh (by decide))
    (AddSeed.pad zero (by decide)) (F.pos.map e) (aa.map e) (bb.map e)
    fa fb (rad.map e) issue
  rw [Stage.view,Line.rename_comp]
  exact step (by rw [Stage.view,depth_rename] at size ⊢;exact size)

theorem VarFrame.compare (F : VarFrame Γ head t f z i r) {i' : Fin n}
    (l : Tree Γ t.slots f t.reg α k 2) (b : Tree Γ t.slots f t.reg β i' 2)
    (hj : j ≤ 1) (fa : avoids 11 α) (fb : avoids 11 β)
    (sem : ∀ {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u},
      Force.extend g Γ Δ → ∀ a b, Pf Δ (tagged 1 a (g k)) 0 → Pf Δ (tagged j b (g i')) 0 →
      MatchVar Δ head (g r) (g z) a b) :
    Fits Γ (t.view f (Stage.Clause.hit 0 (Stage.Clause.free α)
      (MatrixEval.Coding.pair (.lit j) β))) varCost := by
  intro size
  refine pad (atVariable (d:=varCost-20000) (t:=t) (j:=1) F.base (by decide) l size ?_)
    (by unfold varCost;decide)
  intro u Δ g e x nx tx aa
  refine atVariable (t:=t) (d:=varCost-30000) (F.base.map e) hj (b.map e)
    (by rw [depth_rename];exact size) ?_
  intro v Θ h s y ny ty bb
  have p := Force.comp e s
  have q := MP.Tag.mapTag s tx
  have ok := (F.map p).write (DecoderArithmetic.Values.num s nx) ny q ty hj (aa.map s) bb
    ⟨trivial,fa⟩ ⟨trivial,fb⟩ (sem p (h x) y q ty)
  rw [Line.rename_comp,Stage.view,Line.rename_comp]
  exact ok (by rw [Stage.view,depth_rename] at size ⊢;exact size)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
end
