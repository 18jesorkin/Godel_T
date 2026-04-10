import GodelT.Syntax

def I : Exp (α ⇒' α) := (@Exp.S α (α ⇒' α) α) ⬝ (@Exp.K α (α ⇒' α)) ⬝ (@Exp.K α α)

inductive Trans' : (Exp α) → (Exp α) → Type
  | step : (x →β y) → Trans' x y
  | trans: Trans' x y → Trans' y z → Trans' x z

def Trans_appf (f_Trans_f' : Trans' f f') : Trans' (f ⬝ x) (f' ⬝ x) :=
  match f_Trans_f' with
  | Trans'.step f_R_f' => Trans'.step (f_R_f'.app_f)
  | Trans'.trans f_Trans_g g_Trans_f' => Trans'.trans (Trans_appf f_Trans_g) (Trans_appf g_Trans_f')

def Trans_appx (x_Trans_x' : Trans' x x') : Trans' (f ⬝ x) (f ⬝ x') :=
  match x_Trans_x' with
  | Trans'.step x_R_x' => Trans'.step (x_R_x'.app_x)
  | Trans'.trans x_Trans_g g_Trans_x' => Trans'.trans (Trans_appx x_Trans_g) (Trans_appx g_Trans_x')

theorem Trans_I : Nonempty (Trans' (I ⬝ x) x) :=
  by
  simp [I]
  constructor
  apply Trans'.trans
  apply Trans'.step ; apply R.S
  apply Trans'.step ; apply R.K

-- M [xₙ := N]
def varsub (n : String) (α : Ty) (M : Exp β) (N : Exp α) : Exp β :=
  match M with
  | Exp.var m _ =>
      dite (α = β)
      (fun eq₁ => dite (n = m) (fun eq₂ => eq₁ ▸ N) (fun neq => M))
      (fun neq => M)
  | Exp.app f x => (varsub n α f N) ⬝ (varsub n α x N)
  | _ => M

-- λ xₙ : α, M
def lambda (n : String) (α : Ty) (M : Exp β) : Exp (α ⇒' β) :=
  match M with
  | Exp.var m _ =>
      dite (α = β)
      (fun eq₁ => dite (n = m) (fun eq₂ => eq₁ ▸ I) (fun neq => .K ⬝ M))
      (fun neq => .K ⬝ M)
  | Exp.app f x => .S ⬝ (lambda n α f) ⬝ (lambda n α x)
  | _ => .K ⬝ M

-- (λ xₙ : α, M)⬝N  →β^{+}  M[xₙ := N]
theorem correctness {M : Exp β} : Nonempty (Trans' ((lambda n α M) ⬝ N) (varsub n α M N)) :=
  by
  induction M
  case var m γ =>
    simp [lambda, varsub] ; split ; split
    · rename_i eq₁ eq₂ ; rcases eq₁ ; simp ; apply Trans_I
    · constructor ; apply Trans'.step ; apply R.K
    · constructor ; apply Trans'.step ; apply R.K
  case app α' β' f x f_IH x_IH =>
    simp [lambda, varsub]
    rcases f_IH with ⟨f_IH⟩; rcases x_IH with ⟨x_IH⟩
    constructor
    apply Trans'.trans
    apply Trans'.step ; apply R.S
    apply Trans'.trans;
    apply Trans_appf f_IH
    apply Trans_appx x_IH

  all_goals
    simp[lambda, varsub]
    constructor; apply Trans'.step; apply R.K
