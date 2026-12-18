import Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnitTotal
import Q5Bounds.Q5.Lower.Frontend.CodeSearchSame

/-! # Reversing the comparison of an operation on checks

Choose an output on the ground, give it a live check name, and compare
it with the forced output by uniqueness. Reflect equality of those
two checks. This never chooses an iteration graph from a forced
existential. The second input is unused for the successor test. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Force Decide
open Decide.Numericity (CheckRules)
open GraphKit (depth depth_ex depth_and depth_rename)
open SetArithmetic (rename three)
open DecoderArithmetic.Values (Data value rel renRel valueSize)
open Atoms.EqLogic (eqAt)
open private CodeInduction.Line.rename_number from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {p a b z x y u : Fin n} {σ τ : Fin 3 → Fin n}
  {f : Fin n → Fin m} {R : HF.Formula 3}
attribute [local irreducible] Force.tr Force.checkAt

structure Test (Γ : List (HF.Formula n)) (w : Site n) (R : HF.Formula 3) : Prop where
  small : depth R ≤ 200
  rules : CheckRules Γ w
  eqs : Pf Γ (Same.allChecks w) (2^246+31)
  total : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ a b, Pf Δ (number a) T → Pf Δ (number b) T → Pf Δ (value R a b) (2^250)
  forward : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {p σ τ}, Pf Δ (Force.valid (w.map f) p) T → Args Δ (w.map f) σ τ →
    Pf Δ (rename σ R) T → Pf Δ (tr (w.map f) p τ R) (96*T)
  unique : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {p x y u v}, Pf Δ (Force.valid (w.map f) p) T →
      Pf Δ (named (w.map f) x) T → Pf Δ (named (w.map f) y) T →
      Pf Δ (named (w.map f) u) T → Pf Δ (named (w.map f) v) T →
      Pf Δ (tr (w.map f) p (three x y u) R) (96*T) →
      Pf Δ (tr (w.map f) p (three x y v) R) T →
      Pf Δ (eqAt (w.map f) p u v) (2^251)

theorem Test.map (t : Test Γ w R) (i : Force.extend f Γ Δ) : Test Δ (w.map f) R := by
  have h := carry i t.eqs
  rw [Same.allChecks,rename,Same.renClaim] at h
  exact ⟨t.small,t.rules.map i,h,fun j => t.total (comp i j),fun j => t.forward (comp i j),
    fun j => t.unique (comp i j)⟩

private theorem slots (σ : Fin 3 → Fin n) :
    three (σ 0) (σ 1) (σ 2) = σ :=
  funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0)))

private theorem checked (t : Test Γ w R) (v : Pf Γ (Force.valid w p) T)
    (g : Args Γ w σ τ) (h : Pf Γ (tr w p τ R) T)
    (nz : Pf Γ (number z) 24) (b : Pf Γ (rel R (σ 0) (σ 1) z) 24)
    (cz : Pf Γ (checkAt u z) 512) (l : Pf Γ (named w u) T) :
    Pf Γ (rename σ R) (2^251+3000) := by
  let ρ := three (σ 0) (σ 1) z
  let η := three (τ 0) (τ 1) u
  have a : Args Γ w ρ η := by
    constructor
    · exact Fin.cases (g.num 0) (Fin.cases (g.num 1) (Fin.cases (pad nz (by decide)) fun i => i.elim0))
    · exact Fin.cases (g.live 0) (Fin.cases (g.live 1) (Fin.cases l fun i => i.elim0))
    · exact Fin.cases (g.check 0) (Fin.cases (g.check 1) (Fin.cases (pad cz (by decide)) fun i => i.elim0))
  have m := t.forward (sameContext Γ) v a (pad b (by decide))
  have h' : Pf Γ (tr w p (three (τ 0) (τ 1) (τ 2)) R) T := by rwa [slots]
  have e := t.unique (sameContext Γ) v (g.live 0) (g.live 1) l (g.live 2) m h'
  have same := ap (Same.toGround t.eqs v (pad cz (by decide)) (g.check 2)) e
  have eqs : ∀ i, Pf Γ (.eq (ρ i) (σ i)) (2^251+1) :=
    Fin.cases (pad (t.rules.eq.refl (σ 0)) (by decide))
      (Fin.cases (pad (t.rules.eq.refl (σ 1)) (by decide)) (Fin.cases same fun i => i.elim0))
  have s := t.small
  exact pad (ap (t.rules.eq.substitute R (s.trans (by decide)) ρ σ eqs) b) (by omega)

private theorem withLive (t : Test Γ w R) (v : Pf Γ (Force.valid w p) T)
    (g : Args Γ w σ τ) (h : Pf Γ (tr w p τ R) T)
    (nz : Pf Γ (number z) 24) (b : Pf Γ (rel R (σ 0) (σ 1) z) 24)
    (cz : Pf Γ (checkAt u z) 512) : Pf Γ (rename σ R) (2^251+3010) := by
  have l := t.rules.live (sameContext Γ) z u (pad nz (by decide)) cz
  let A := named w u
  have i := addContext Γ A
  have a : Args (A :: Γ) w σ τ := g.map i
  have s : Pf (A :: Γ) (rename σ R) (2^251+3000) := checked (t.map i)
    (carryValid i v) a (Order.extra A h) (Order.extra A nz)
    (Order.extra A b) (Order.extra A cz) (get List.mem_cons_self)
  apply (l.cut s).enlarge _ (by decide)
  have k := t.small
  simp only [price,depth,depth_rename,K,named]; omega

open private CodeInduction.Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

private theorem withName (t : Test Γ w R) (v : Pf Γ (Force.valid w p) T)
    (g : Args Γ w σ τ) (h : Pf Γ (tr w p τ R) T)
    (nz : Pf Γ (number z) 24) (b : Pf Γ (rel R (σ 0) (σ 1) z) 24) :
    Pf Γ (rename σ R) (2^251+3060) := by
  have m := t.rules.total (sameContext Γ) z (pad nz (by decide))
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=checkAt 0 z.succ)
  have q := carry i nz
  rw [CodeInduction.Line.rename_number] at q
  have k := carry i b
  rw [renRel] at k
  have r := withLive (z:=z.succ) (u:=0) (t.map i) (carryValid i v) (g.map i)
    (carryTr i h) q k (get List.mem_cons_self)
  rw [← CodeInduction.Line.rename_comp] at r
  apply pad (m.exE (q:=rename σ R) r ?_ ?_) (by decide)
  · have := checkDepth 0 z.succ
    rw [price,depth_ex]; unfold K; omega
  · have := t.small
    rw [price,depth_rename]; unfold K; omega

theorem recover (t : Test Γ w R) (v : Pf Γ (Force.valid w p) T)
    (g : Args Γ w σ τ) (h : Pf Γ (tr w p τ R) T) :
    Pf Γ (rename σ R) (2^251+3110) := by
  let r := andF (number 0) (rel R (σ 0).succ (σ 1).succ 0)
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=r)
  have a : Pf (r :: Γ.map (rename Fin.succ)) r 0 := get List.mem_cons_self
  have k := valueSize t.small (σ 0) (σ 1)
  change depth (ex r) ≤ 220 at k
  rw [depth_ex] at k
  have m : price r ≤ K := by unfold price K; omega
  have out := withName (z:=0) (t.map i) (carryValid i v) (g.map i) (carryTr i h)
    (a.left m) (a.right m)
  rw [← CodeInduction.Line.rename_comp] at out
  have yes := t.total (sameContext Γ) (σ 0) (σ 1) (g.num 0) (g.num 1)
  change Pf Γ (ex r) (2^250) at yes
  apply pad (yes.exE (q:=rename σ R) out ?_ ?_) (by decide)
  · rw [price,depth_ex]; unfold K; omega
  · have := t.small
    rw [price,depth_rename]; unfold K; omega

theorem Test.agrees (t : Test Γ w R) : Agrees Γ w R := by
  intro z m Δ f i p σ τ v g
  have l := lowRename σ z
  have r := lowTr (w.map f) p τ z
  constructor
  · have j := addContext Δ (rename σ R)
    have a : Pf (rename σ R :: Δ) (tr (w.map f) p τ R) (96*T) :=
      t.forward (comp i j) (carryValid j v) (g.map j) (get List.mem_cons_self)
    exact pad (introPf a l r) (by unfold cost T; omega)
  · have j := addContext Δ (tr (w.map f) p τ R)
    have a : Pf (tr (w.map f) p τ R :: Δ) (rename σ R) (2^251+3110) :=
      recover (p:=p) (σ:=σ) (τ:=τ) ((t.map i).map j) (Order.extra _ v) (g.map j) (get List.mem_cons_self)
    exact pad (introPf a r l) (by unfold cost; omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation
end
