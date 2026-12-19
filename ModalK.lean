namespace ModalK

inductive Form where
  | var : Nat → Form
  | bot : Form
  | imp : Form → Form → Form
  | box : Form → Form
  deriving Repr, DecidableEq

infixr:25 " ⟶ " => Form.imp
prefix:max "□" => Form.box

namespace Form

def neg (φ : Form) : Form := φ ⟶ bot

def dia (φ : Form) : Form := neg (□(neg φ))

end Form

structure Model where (W : Type) (R : W → W → Prop) (V : Nat → W → Prop)

def Sat (M : Model) : M.W → Form → Prop
  | w, .var n   => M.V n w
  | _, .bot     => False
  | w, .imp φ ψ => Sat M w φ → Sat M w ψ
  | w, .box φ   => ∀ v, M.R w v → Sat M v φ

def Valid (φ : Form) : Prop := ∀ (M : Model) (w : M.W), Sat M w φ

inductive Deriv : Form → Prop
  | ax1 (φ ψ : Form) : Deriv (φ ⟶ (ψ ⟶ φ))
  | ax2 (φ ψ χ : Form) : Deriv ((φ ⟶ (ψ ⟶ χ)) ⟶ ((φ ⟶ ψ) ⟶ (φ ⟶ χ)))
  | dne (φ : Form) : Deriv (((φ ⟶ Form.bot) ⟶ Form.bot) ⟶ φ)
  | distK (φ ψ : Form) : Deriv (□(φ ⟶ ψ) ⟶ (□φ ⟶ □ψ))
  | mp {φ ψ : Form} : Deriv (φ ⟶ ψ) → Deriv φ → Deriv ψ
  | nec {φ : Form} : Deriv φ → Deriv (□φ)

theorem deriv_imp_self (φ : Form) : Deriv (φ ⟶ φ) :=
  Deriv.mp (Deriv.mp (Deriv.ax2 φ (φ ⟶ φ) φ) (Deriv.ax1 φ (φ ⟶ φ))) (Deriv.ax1 φ φ)

example (φ : Form) : Deriv (□(φ ⟶ φ)) := Deriv.nec (deriv_imp_self φ)

theorem box_mono {φ ψ : Form} (h : Deriv (φ ⟶ ψ)) : Deriv (□φ ⟶ □ψ) :=
  Deriv.mp (Deriv.distK φ ψ) (Deriv.nec h)

theorem soundness {φ : Form} (h : Deriv φ) : Valid φ := by
  induction h with
  | ax1 φ ψ => exact fun M w => (fun hφ _ => hφ : Sat M w φ → Sat M w ψ → Sat M w φ)
  | ax2 φ ψ χ => exact fun M w => (fun f g hφ => f hφ (g hφ) : (Sat M w φ → Sat M w ψ → Sat M w χ) → (Sat M w φ → Sat M w ψ) → Sat M w φ → Sat M w χ)
  | dne φ => exact fun M w => (fun h => Classical.byContradiction h : ((Sat M w φ → False) → False) → Sat M w φ)
  | distK φ ψ => exact fun M w => (fun h₁ h₂ v hv => h₁ v hv (h₂ v hv) : (∀ v, M.R w v → Sat M v φ → Sat M v ψ) → (∀ v, M.R w v → Sat M v φ) → ∀ v, M.R w v → Sat M v ψ)
  | @mp φ ψ _ _ ih₁ ih₂ => exact fun M w => (ih₁ M w : Sat M w φ → Sat M w ψ) (ih₂ M w)
  | @nec φ _ ih => exact fun M w => (fun v _ => ih M v : ∀ v, M.R w v → Sat M v φ)

def deadEnd : Model := ⟨Unit, fun _ _ => False, fun _ _ => False⟩

theorem T_not_valid : ¬ Valid (□(Form.var 0) ⟶ Form.var 0) :=
  fun h => (h deadEnd () : (∀ _ : Unit, False → False) → False) (fun _ hv => hv)

theorem T_not_derivable : ¬ Deriv (□(Form.var 0) ⟶ Form.var 0) :=
  fun h => T_not_valid (soundness h)

theorem T_of_refl (M : Model) (hR : ∀ w, M.R w w) (φ : Form) (w : M.W) : Sat M w (□φ ⟶ φ) :=
  (fun h => h w (hR w) : (∀ v, M.R w v → Sat M v φ) → Sat M w φ)

theorem four_of_trans (M : Model) (hR : ∀ u v x, M.R u v → M.R v x → M.R u x) (φ : Form) (w : M.W) : Sat M w (□φ ⟶ □□φ) :=
  (fun h v hv x hx => h x (hR w v x hv hx) : (∀ v, M.R w v → Sat M v φ) → ∀ v, M.R w v → ∀ x, M.R v x → Sat M x φ)

end ModalK
