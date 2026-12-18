import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMultipleAll

/-! # Coding an arbitrary semantic predicate on a finite address segment

Each address below the declared length names one factor. First separate
the addresses satisfying the predicate. Then take the internally coded
product of precisely the selected factors. Each lookup uses the same
modulus and product chosen by that construction.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Row.MP.Witness.Reach (Base)
open Row.MP.Witness.Reach.Pure (Mod Div)
open Row.Rejection.Probe.Logic
open Row.Rejection.Probe.Logic.Finite (Stage Bit)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open Strong (Pf pad get ap carry fit room)
open HistoryAgreement.Graph (Ground)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {q : HF.Formula n}
    {P : HF.Formula 5} {σ : Fin 4 → Fin n} {U B M l H i s u v : Fin n}

structure Packed (Γ : List (HF.Formula n)) (P : HF.Formula 5) (σ : Fin 4 → Fin n)
    (l M v : Fin n) : Prop where
  small : depth P ≤ 1000
  coded : ∃ H, Pf Γ (Strong.law P l H σ) 0 ∧ AddSeed.Pf Γ (Stage l M H l v) 0

theorem Packed.map (c : Packed Γ P σ l M v) (e : Force.extend f Γ Δ) :
    Packed Δ P (f ∘ σ) (f l) (f M) (f v) := by
  obtain ⟨H,t,b⟩ := c.coded
  have p := carry e t
  have q := Values.carry e b
  rw [Strong.renameLaw] at p
  rw [Stage.map] at q
  exact ⟨c.small,f H,p,q⟩

private theorem select (small : depth P ≤ 1000)
    (law : Pf Γ (Strong.law P l H σ) 0) (i : Fin n) :
    Pf Γ ((HF.Formula.mem i H).imp (Strong.part P l σ i)) 26 ∧
    Pf Γ ((Strong.part P l σ i).imp (.mem i H)) 26 := by
  have b := Strong.rowSize small l.succ H.succ (Fin.succ ∘ σ) 0
  have t := (law.allE i).enlarge (max_le le_rfl (fit (by
    change depth (.all (Strong.row P l.succ H.succ (Fin.succ ∘ σ) 0)) ≤ 4000
    rw [depth]; omega))) le_rfl
  rw [Strong.renameRow] at t
  have r := fit ((Strong.rowSize small l H σ i).trans (by decide))
  have a : Pf Γ (Strong.row P l H σ i) 2 := t
  exact ⟨a.left r,a.right r⟩

theorem Packed.read (c : Packed Γ P σ l M v)
    (m : Mod Γ M i s u B) (il : AddSeed.Pf Γ (.mem i l) 0)
    (src : Pf Γ (Div B v) d) : Pf Γ (Strong.test P σ i) (max d 1024+100) := by
  obtain ⟨H,t,g⟩ := c.coded
  have b : Pf Γ (Bit B H i l v) 1000 :=
    (Finite.Stage.hit g m il).enlarge (by decide) le_rfl
  have p := ap (b.left (fit ((Bit.size ..).trans (by decide)))) src
  have a := ap (select c.small t i).1 (p.right (of_decide_eq_true rfl))
  exact pad (a.right (fit ((Strong.partSize c.small l σ i).trans (by decide)))) (by omega)

theorem Packed.write (c : Packed Γ P σ l M v)
    (m : Mod Γ M i s u B) (il : AddSeed.Pf Γ (.mem i l) 0)
    (src : Pf Γ (Strong.test P σ i) d) : Pf Γ (Div B v) (max d 1024+100) := by
  obtain ⟨H,t,g⟩ := c.coded
  have y : Pf Γ (.mem i l) 0 := il.enlarge (by decide) le_rfl
  have u := ap (select c.small t i).2
    (y.andI src (fit ((Strong.partSize c.small l σ i).trans (by decide))))
  have b : Pf Γ (Bit B H i l v) 1000 :=
    (Finite.Stage.hit g m il).enlarge (by decide) le_rfl
  exact pad (ap (b.right (fit ((Bit.size ..).trans (by decide))))
    (y.andI u (of_decide_eq_true rfl))) (by omega)

theorem withPacked (A : Base Γ) (G : Ground Γ U)
    (pay₁ : Order.closed n (RawSeparate.sepF Finite.multipleTest) ∈ Γ)
    (pay₂ : Order.closed n (RawSeparate.sepF Finite.productTest) ∈ Γ)
    (pay₃ : Order.closed n (RawSeparate.sepF P) ∈ Γ)
    (small : depth P ≤ 1000) (nl : AddSeed.Pf Γ (number l) 512)
    (σ : Fin 4 → Fin n) (sq : depth q ≤ 2^245)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ M v, AddSeed.Pf Δ (number M) 0 → AddSeed.Pf Δ (number v) 0 →
        Packed Δ P (f ∘ σ) (f l) M v → Pf Δ (rename f q) d) :
    Pf Γ q (max d (2^232+2^230)+10100) := by
  let H := Strong.law P l.succ 0 (Fin.succ ∘ σ)
  let Θ := H :: Γ.map (rename Fin.succ)
  let j := Strong.bind Γ H
  have y := Strong.separate pay₃ small l σ
  have result : Pf Θ (rename Fin.succ q) (max d (2^232+2^230)+10000) := by
    refine Finite.build (d:=d) (A.map j) (G.map j) (Values.closedMap j pay₁)
      (Values.closedMap j pay₂) (Values.num j nl) 0 (by rw [depth_rename];exact sq) ?_
    intro m Δ g e M v nm nv s
    have t := carry e (get (Γ:=Θ) (p:=H) (d:=0) List.mem_cons_self)
    unfold H at t
    rw [Strong.renameLaw] at t
    rw [Line.rename_comp]
    exact body (Force.comp j e) M v nm nv ⟨small,g 0,t,s⟩
  exact pad (y.exE (p:=H) (q:=q) result
    (room ((Strong.subsetSize small l σ).trans (by decide)))
    (by unfold price Strong.K;omega)) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
