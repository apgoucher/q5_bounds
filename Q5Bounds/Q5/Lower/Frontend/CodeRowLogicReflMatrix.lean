import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflBase

/-! # Witnesses for the substitution matrix after proving its conclusion

The matrix asks for a sufficient set of implications, and its auxiliary
slots may coincide. With the conclusion already proved, use its code in
all auxiliary formula slots. Use one actual term row twice. The remaining
comparisons are reflexivities of the formula and of the value.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Equal
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open MatrixEval.RejectPath (Pattern)
open Strong (Pf pad fit get carry extra ap)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open Recognize (site)
open Children (up bindSlots)
open DecoderArithmetic (Build done)
open MP (Move sat satDepth)
open MP.Tag (mapPair mapLit openCode cancel)
open MP.Tag.Shell (injective)
open private MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_ex Line.rename_or
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {X Y Z W a t r x y i j k u v U T D σ : Fin n}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {p q : HF.Formula n}

open private Refl.termMap from Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflBase

def witnesses (f : Fin 17 → Fin n) (x v : Fin n) : Fin 18 → Fin n :=
  Fin.cases x (Fin.cases x (Fin.cases (f 10) (Fin.cases (f 10) (Fin.cases (f 10)
    (Fin.cases (f 10) (Fin.cases v (Fin.cases v (f ∘ up 7))))))))

theorem inherited (f : Fin 17 → Fin n) (x v : Fin n) :
    witnesses f x v ∘ up 8 = f ∘ up 7 := by
  funext i
  rfl

private theorem lineMap (ρ : Fin 18 → Fin n) (i : Fin 18) :
    rename ρ (Quantified.atLine i) =
      sat (ρ (Quantified.ambient 2)) (ρ (Quantified.ambient 3)) (ρ i) (ρ 10) := by
  rw [Quantified.atLine,Children.answer,Line.rename_comp,Decoder.four_map,MP.satAt]

def repeated (p q : HF.Formula n) (v : Fin n) :=
  Quantified.substTest p p p p p q q (.eq v v)

theorem matrixMap (f : Fin 17 → Fin n) (x v : Fin n) :
    rename (witnesses f x v) (Quantified.matrix 5) =
      repeated (sat (f (site 2)) (f (site 3)) (f 10) (f 9))
        (tripleF (f (site 4)) x (f 9) v) v := by
  simp only [Quantified.matrix,Quantified.substTest,Quantified.double,Line.rename_and,
    rename,lineMap,Refl.termMap,repeated]
  rfl

private theorem fill (hp : depth p ≤ 200) (hq : depth q ≤ 200)
    (u : Pf Γ p (2^233+160)) (w : Pf Γ q 0) (rv : Pf Γ (.eq v v) 2) :
    Build Γ (repeated p q v) Strong.K (2^233+210) := by
  have i : Pf Γ ((p.imp p).imp p) (2^233+162) :=
    Recognize.close (by rw [depth];omega) (by omega) (extra _ u)
  have j : Pf Γ (q.imp (q.imp (p.imp (.eq v v)))) 8 := by
    apply (extra p (extra q (extra q rv))).impI.impI.impI.enlarge
    · simp only [price,depth,Strong.K]
      omega
    · decide
  have k : Pf Γ ((HF.Formula.eq v v).imp (p.imp p)) 4 := by
    have idt : Pf (p :: HF.Formula.eq v v :: Γ) p 0 := get List.mem_cons_self
    apply idt.impI.impI.enlarge
    · simp only [price,depth,Strong.K]
      omega
    · decide
  exact (done i).and ((done i).and ((done w).and ((done w).and ((done j).and (done k)))))

theorem atValue (e : Force.extend f seeded Γ)
    (root : Pf Γ (sat (f (site 2)) (f (site 3)) (f 10) (f 9)) (2^233+160))
    (val : Pf Γ (tripleF (f (site 4)) x (f 9) v) 0) :
    Pf Γ (rename (f ∘ up 7) (bindSlots 8 (Quantified.matrix 5))) (2^234) := by
  let ρ := witnesses f x v
  have out : Build Γ (rename ρ (Quantified.matrix 5)) Strong.K (2^233+210) := by
    rw [matrixMap]
    exact fill (by rw [satDepth];decide) (of_decide_eq_true rfl) root val
      (Order.AtRank.refl (by decide) (lookupBase.map e).eq v)
  have bound := (Quantified.checkedMatrix 5 (by decide)).bound
  have c : price (rename ρ (Quantified.matrix 5)) ≤ Strong.K := by
    rw [price,depth_rename]
    unfold Strong.K
    omega
  have h := Quantified.introMatrix 5 (by decide) ρ (out c)
  rw [inherited] at h
  exact pad h (by decide)

theorem fromTotal (e : Force.extend f seeded Γ)
    (root : Pf Γ (sat (f (site 2)) (f (site 3)) (f 10) (f 9)) (2^233+160))
    (val : Pf Γ (ex (tripleF (f (site 4)).succ X.succ (f 9).succ 0)) (2^232)) :
    Pf Γ (rename (f ∘ up 7) (bindSlots 8 (Quantified.matrix 5))) (2^235) := by
  let P := tripleF (f (site 4)).succ X.succ (f 9).succ 0
  let q := rename (f ∘ up 7) (bindSlots 8 (Quantified.matrix 5))
  let i := Strong.bind Γ P
  have body : Pf (P :: Γ.map (rename Fin.succ)) (rename Fin.succ q) (2^234) := by
    unfold q
    rw [Line.rename_comp]
    have t := carry i root
    rw [MP.satMap] at t
    exact atValue (f:=Fin.succ ∘ f) (x:=X.succ) (v:=0) (Force.comp e i) t
      (get List.mem_cons_self)
  have sm : price q + 64 ≤ Strong.K := by
    have b := (Children.Solves.bindSlotsAt (s:=placement) (a:=3) (σ:=2) (b:=950) (d:=600) 8
      (Quantified.checkedMatrix 5 (by decide)) (by decide)).bound
    unfold q
    rw [price,depth_rename]
    unfold Strong.K
    omega
  exact pad (val.exE (p:=P) (q:=q) body (of_decide_eq_true rfl) sm) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Equal
end
