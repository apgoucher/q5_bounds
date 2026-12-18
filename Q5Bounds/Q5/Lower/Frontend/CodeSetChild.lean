import Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof

/-! # Reading an earlier line at an arbitrary formula and assignment

The ambient slots are retained from the active row. Only the
line, formula and assignment need be supplied by the decoder. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Children
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction CodeInduction.Line
open Source.Forcing Source.Forcing.Arithmetic.Test
open Line.Ground (invariantF beforeF lineF rotate premise)
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n d : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}

abbrev cap := 4*2^246
abbrev D (Γ : List (HF.Formula n)) (p : HF.Formula n) (d : Nat) := Deriv Γ p cap d

def screen (s : Fin 6 → Fin n) := rename (fun _ => s 1) Line.acceptable
def book (s : Fin 6 → Fin n) := rename (Atomic.five (s 1) (s 2) (s 3) (s 4) (s 5)) bookF
def active (s : Fin 6 → Fin n) (y a σ : Fin n) :=
  rename (Decoder.four (s 3) y a σ) replay.line
def answer (s : Fin 6 → Fin n) (a σ : Fin n) :=
  rename (Decoder.four (s 2) (s 3) a σ) satF

structure Frame (Γ : List (HF.Formula n)) (s : Fin 6 → Fin n) : Prop where
  prev : D Γ (rename s (beforeF (invariantF Line.acceptable))) 0
  checked : D Γ (screen s) 0
  valid : D Γ (book s) 0

private def atChild (s : Fin 6 → Fin n) (y : Fin n) : Fin 6 → Fin n :=
  Fin.cases y (s ∘ Fin.succ)

private theorem costs {u : HF.Formula 8} (small : depth u ≤ 2^245+970) :
    price (beforeF (.all (.all u))) ≤ cap ∧
    price (.all (.all u)) ≤ cap ∧ price (.all u) ≤ cap := by
  simp only [price,beforeF,depth,depth_rename,cap]
  omega

private theorem atMember {u : HF.Formula 6} (y : Fin n)
    (f : D Γ (rename s (beforeF u)) 0) (room : price (beforeF u) ≤ cap)
    (link : D Γ (.mem y (s 0)) d) :
    D Γ (rename (atChild s y) u) (max 2 d + 1) := by
  have h := f.specialise y room
  have e : Fin.cases y s ∘ (Fin.cases 0 (fun i => i.succ.succ) : Fin 6 → Fin 7)
      = atChild s y := funext (Fin.cases rfl fun _ => rfl)
  rw [rename,rename,Line.rename_comp,e] at h
  exact (h.mp link).enlarge (max_le le_rfl le_rfl) le_rfl

def pack (s : Fin 6 → Fin n) (y a σ : Fin n) : Fin 8 → Fin n :=
  Fin.cases σ (Fin.cases a (atChild s y)) ∘ rotate

private theorem line (f : Frame Γ s) (y a σ : Fin n) (link : D Γ (.mem y (s 0)) d) :
    D Γ (rename (pack s y a σ) (.imp (premise Line.acceptable) Line.Ground.response))
      (max 2 d + 5) := by
  have r := costs (Line.Ground.depth_line Line.acceptable_depth245)
  have h := atMember y f.prev r.1 link
  have x := (h.specialise a r.2.1).specialise σ r.2.2
  rw [lineF,Line.rename_comp] at x
  exact x

open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

private theorem packEq (s : Fin 6 → Fin n) (y a σ : Fin n) :
    rename (pack s y a σ) (premise Line.acceptable) =
      andF (screen s) (andF (book s) (active s y a σ)) := by
  simp only [premise, Line.rename_and, Line.rename_comp, Atomic.mapFive, Decoder.four_map]
  rfl

private theorem prices {u v : HF.Formula 8} {α β γ : HF.Formula n}
    {t : Fin 8 → Fin n} (b : depth (rename rotate (.imp u v)) ≤ 2^245+970)
    (eq : rename t u = andF α (andF β γ)) :
    price (andF α (andF β γ)) ≤ cap ∧ price (andF β γ) ≤ cap := by
  have k := congrArg depth eq
  simp only [depth_rename,depth] at b
  rw [depth_rename,depth_and] at k
  unfold price cap
  rw [depth_and]
  omega

theorem Frame.child (f : Frame Γ s) (y a σ : Fin n)
    (link : D Γ (.mem y (s 0)) d) (test : D Γ (active s y a σ) d) :
    D Γ (answer s a σ) (d+49) := by
  obtain ⟨price₁,price₂⟩ := prices (Line.Ground.depth_line Line.acceptable_depth245)
    (packEq s y a σ)
  have g := line f y a σ link
  rw [rename,packEq,Line.Ground.response,Line.rename_comp,Decoder.four_map] at g
  exact (g.mp (f.checked.andI (f.valid.andI test price₂) price₁)).enlarge
    (max_le le_rfl le_rfl) (by omega)

end Q5Bounds.Frontend.SetProof.Children
end
