import GodelT.Measure

inductive fully_app : Exp α → Prop
| var (n : String) (α : Ty)              : fully_app (.var n α)
| K {α β : Ty}{x : Exp α} {y : Exp β} : fully_app (.K ⬝ x ⬝ y)
| S {α β γ: Ty}{x : Exp (γ ⇒' β ⇒' α)} {y : Exp (γ ⇒' β)} {z : Exp γ}
                                      : fully_app (.S ⬝ x ⬝ y ⬝ z)
| zero : fully_app (.zero)
| succ {n : Exp .nat} : fully_app (.succ ⬝ n)
| recN {α : Ty} {n : Exp .nat} {e : Exp α} {f : Exp (.nat ⇒' α ⇒' α)}
        : fully_app (.recN ⬝ e ⬝ f ⬝ n)
| app_x {α : Ty} {f : Exp (β ⇒' α)} {x : Exp β}
                                      : fully_app (f) → fully_app (f ⬝ x)

theorem SN_R : (x →β y) → Nonempty (SN x) → Nonempty (SN y) :=
  by
  intro x_R_y SN_x
  rcases SN_x with ⟨SN_x⟩ ; rcases SN_x with ⟨SN_x⟩
  apply Nonempty.intro ?_
  exact SN_x y x_R_y

theorem SN_invR  {x : Exp α}: ((y : Exp α) → (x →β y) → Nonempty (SN y)) → Nonempty (SN x) :=
  by
  intro SN_x
  apply Nonempty.intro
  constructor
  intro y x_R_y
  exact Classical.choice $ SN_x y x_R_y

theorem SN_inv_appx {f :  Exp (α ⇒' β)} {x : Exp α} : Nonempty (SN (f ⬝ x)) → Nonempty (SN x) :=
  by
  generalize eq : f⬝x = fx
  intro SN_fx ; revert eq x f
  rcases SN_fx with ⟨SN_fx⟩
  induction SN_fx ; clear fx
  rename_i fx SN_fx fx_IH
  intro f x eq
  subst eq
  constructor ; constructor
  intro x' x_R_x'
  exact Classical.choice $ @fx_IH (f ⬝ x') (R.app_x x_R_x') f x' rfl

theorem SN_inv_appf {f :  Exp (α ⇒' β)} {x : Exp α} : Nonempty (SN (f ⬝ x)) → Nonempty (SN f) :=
  by
  generalize eq : f⬝x = fx
  intro SN_fx ; revert eq x f
  rcases SN_fx with ⟨SN_fx⟩
  induction SN_fx ; clear fx
  rename_i fx SN_fx fx_IH
  intro f x eq
  subst eq
  constructor ; constructor
  intro f' f_R_f'
  exact Classical.choice $ @fx_IH (f' ⬝ x) (R.app_f f_R_f') f' x rfl


def Red (e : Exp α) : Prop :=
  match α,e with
  | Ty.nat,       n => Nonempty (SN n)
  | Ty.arrow α β, f => ∀ x, Red x → Red (f ⬝ x)

theorem CR : ((x : Exp α) → (Red x) → Nonempty (SN x))
                ∧ ((x : Exp α) → (y : Exp α) → (x →β y) → Red x → Red y)
                ∧ ((x : Exp α) → (fullyapp_x : fully_app x) → (∀ y, (x →β y) → Red y) → Red x)
  :=
  by
  induction α
  case nat =>
    simp [Red]
    apply And.intro
    · apply SN_R
    · exact fun x fullyapp_x a => SN_invR a
  case arrow α β α_IH β_IH =>
    rcases α_IH with ⟨CR1_α, CR2_α, CR3_α⟩
    rcases β_IH with ⟨CR1_β, CR2_β, CR3_β⟩
    apply And.intro
    · intro f Red_f ; simp [Red] at Red_f
      specialize CR1_β (f ⬝ (.var "" α))
      specialize Red_f (.var "" α)
      specialize CR3_α (.var "" α) (fully_app.var "" α)
      apply SN_inv_appf ; apply CR1_β ; apply Red_f ; apply CR3_α
      intro e absurd ; cases absurd
    · apply And.intro
      · intro f g f_R_g Red_f ; simp [Red]
        intro x Red_x
        apply CR2_β
        apply f_R_g.app_f
        exact (Red_f x ∘ fun a => Red_x) α
      · intro f fullyapp_f f_h ; simp [Red]
        intro x Red_x
        specialize CR1_α x Red_x ; rcases CR1_α with ⟨SN_x⟩
        induction SN_x ; clear x ; rename_i x SN_x x_IH
        apply CR3_β ; apply fully_app.app_x fullyapp_f
        intro e fx_R_e
        cases fx_R_e
        · cases fullyapp_f ; rename_i absurd ; cases absurd
        · cases fullyapp_f ; rename_i fullyapp_Sx ; cases fullyapp_Sx ; rename_i absurd ; cases absurd
        · rename_i f' f_R_f' ; exact (f_h f' f_R_f' x ∘ fun a => Red_x) α
        · rename_i x' x_R_x'
          apply x_IH ; apply x_R_x' ; apply CR2_α ; apply x_R_x' ; apply Red_x
        · cases fullyapp_f ; rename_i fullyapp_recNe ; cases fullyapp_recNe ; rename_i absurd ; cases absurd
        · cases fullyapp_f ; rename_i fullyapp_recNe ; cases fullyapp_recNe ; rename_i absurd ; cases absurd

theorem Red_SN : (x : Exp α) → (Red x) → Nonempty (SN x) := CR.left

theorem Red_R : (x : Exp α) → (y : Exp α) → (x →β y) → Red x → Red y := CR.right.left

theorem Red_invR : (x : Exp α) → (fullyapp_x : fully_app x) → (∀ y, (x →β y) → Red y) → Red x
  := CR.right.right

theorem Red_var : Red (.var α n) :=
  by
  refine Red_invR (Exp.var α n) (fully_app.var α n) ?_
  intro e absurd ; cases absurd

theorem Red_K (Red_x : @Red α x) (Red_y : @Red β y) : Red (.K ⬝ x ⬝ y) :=
  by
  have SN_x := Classical.choice $ Red_SN x Red_x
  revert y ; revert Red_x
  induction SN_x ; clear x ; rename_i x SN_x x_IH
  intro Red_x y Red_y
  have SN_y := Classical.choice $ Red_SN y Red_y
  induction SN_y ; clear y ; rename_i y SN_y y_IH
  refine Red_invR (Exp.K ⬝ x ⬝ y) fully_app.K ?_
  intro e Kxy_R_e
  cases Kxy_R_e
  · assumption
  · rename_i e Kx_R_e
    cases Kx_R_e
    · rename_i e absurd ; cases absurd
    · rename_i x' x_R_x' ; apply x_IH ; assumption ; exact Red_R x x' x_R_x' Red_x ; assumption
  · rename_i y' y_R_y' ; apply y_IH ; assumption ; exact Red_R y y' y_R_y' Red_y

theorem Red_S {x : Exp (α ⇒' β ⇒' γ)} {y : Exp (α ⇒' β)} {z : Exp α}
  : Red (x) → Red (y) → Red (z) → Red (.S ⬝ x ⬝ y ⬝ z) :=
  by
  intro Red_x Red_y Red_z
  revert Red_z z ; revert Red_y y
  have SN_x : SN x := Classical.choice $ Red_SN x Red_x ; revert Red_x
  induction SN_x
  clear x ; rename_i x SN_x x_IH ; clear SN_x
  replace x_IH := fun x' x_R_x' Red_x' y₁ Red_y₁ z₁ Red_z₁ => @x_IH x' x_R_x' Red_x' y₁ Red_y₁ z₁ Red_z₁

  intro Red_x y Red_y
  revert x_IH ; revert Red_x x
  have SN_y : SN y := Classical.choice $ Red_SN y Red_y ; revert Red_y
  induction SN_y
  clear y ; rename_i y SN_y y_IH ; clear SN_y
  replace y_IH := fun y' y_R_y' Red_y' x₁ Red_x₁ x₁_IH z₁ Red_z₁ =>  @y_IH y' y_R_y' Red_y' x₁ Red_x₁ x₁_IH z₁ Red_z₁

  intro Red_y x Red_x x_IH z Red_z
  revert y_IH ; revert Red_y y ; revert x_IH ; revert Red_x x
  have SN_z : SN z := Classical.choice $ Red_SN z Red_z ; revert Red_z
  induction SN_z
  clear z ; rename_i z SN_z z_IH ; clear SN_z
  replace z_IH := fun z' z_R_z' Red_z' x₁ Red_x₁ x₁_IH y₁ Red_y₁ y₁_IH => @z_IH z' z_R_z' Red_z' x₁ Red_x₁ x₁_IH y₁ Red_y₁ y₁_IH

  intro Red_z x Red_x x_IH y Red_y y_IH
  apply Red_invR (.S ⬝ x ⬝ y ⬝ z) fully_app.S
  intro e Sxyz_R_e
  cases Sxyz_R_e
  · clear z_IH y_IH x_IH
    have Red_xz : Red (x⬝ z) := Red_x z Red_z
    have Red_yz : Red (y ⬝ z) := Red_y z Red_z
    have Red_xzyz : Red (x ⬝ z ⬝ (y ⬝ z)) := Red_xz (y ⬝ z) Red_yz
    assumption

  · rename_i e Sxy_R_e
    cases Sxy_R_e
    · rename_i Sx' Sx_R_Sx'
      cases Sx_R_Sx'
      · rename_i S' S_R_S'
        cases S_R_S'
      · rename_i x' x_R_x'
        apply x_IH
        · exact x_R_x'
        · exact Red_R x x' x_R_x' Red_x
        · exact Red_y
        · exact Red_z
    · rename_i y' y_R_y'
      apply y_IH
      · exact y_R_y'
      · exact Red_R y y' y_R_y' Red_y
      · exact Red_x
      · apply x_IH
      · exact Red_z

  · rename_i z' z_R_z'
    apply z_IH
    · exact z_R_z'
    · exact Red_R z z' z_R_z' Red_z
    · exact Red_x
    · exact x_IH
    · exact Red_y
    · apply y_IH

theorem Red_zero : Red (.zero) :=
  by
  refine Red_invR Exp.zero fully_app.zero ?_
  intro e absurd ; cases absurd

theorem Red_succ (Red_n : Red n) : Red (.succ ⬝ n) :=
  by
  simp [Red] at *
  rcases Red_n with ⟨SN_n⟩
  induction SN_n ; clear n ; rename_i n SN_n n_IH
  constructor ; constructor
  intro e succn_R_e
  cases succn_R_e
  · rename_i e absurd ; cases absurd
  · rename_i n' n_R_n' ; apply Classical.choice ; apply n_IH ; assumption

theorem Red_invSucc : Red (.succ ⬝ n) → Red n :=
  by
  simp [Red]
  apply SN_inv_appx

--Credit to this repo:
-- https://github.com/surciuoli/lambda-c
theorem Red_recN {z : Exp α} {f : Exp (.nat ⇒' α ⇒' α)} {n : Exp .nat} :
  SN z → SN f → (SN_n : SN n) →
  Acc Nat_lex ((v SN_n).length, num_succ n) →
  Red z → Red f → Red (.recN ⬝ z ⬝ f ⬝ n) :=
  by
  intro SN_z ; revert n f
  induction SN_z ; clear z ; rename_i z SN_z z_IH ; clear SN_z
  intro f n SN_f ; revert n ; revert z_IH z
  induction SN_f ; clear f ; rename_i f SN_f f_IH ; clear SN_f
  intro z z_IH n SN_n Acc_pt
  generalize eq : ((v SN_n).length, num_succ n) = pt at Acc_pt; revert eq SN_n n
  induction Acc_pt ; clear pt ; rename_i pt Acc_pt pt_IH

  intro n SN_n eq Red_z Red_f ; subst eq
  apply Red_invR
  apply fully_app.recN
  intro e recNzfn_R_e
  cases recNzfn_R_e
  · rename_i e recNzf_R_e ; cases recNzf_R_e
    · rename_i e recNz_R_e ; cases recNz_R_e
      · rename_i e absurd ; cases absurd
      · rename_i z' z_R_z'
        refine z_IH z' z_R_z' (Classical.choice $ Red_SN f Red_f) SN_n lex_wellfounded (Red_R z z' z_R_z' Red_z) Red_f
    · rename_i f' f_R_f'
      refine f_IH f' f_R_f' z_IH SN_n lex_wellfounded Red_z (Red_R f f' f_R_f' Red_f)
  · rename_i n' n_R_n'
    rcases SN_n with ⟨SN_n⟩
    specialize pt_IH ((v $ SN_n n' n_R_n').length, num_succ n')
    apply @pt_IH ?_ n' (SN_n n' n_R_n') rfl Red_z Red_f
    apply Prod.Lex.left
    exact step_len_v SN_n n_R_n'
  · assumption
  · rename_i n
    suffices suffice : Red (Exp.recN ⬝ z ⬝ f ⬝ n) from
      by
      have Red_n : Red n := by simp [Red] ; exact SN_inv_appx $ Nonempty.intro SN_n
      simp [Red] at Red_f
      specialize Red_f n Red_n
      specialize Red_f (Exp.recN ⬝ z ⬝ f ⬝ n) suffice
      assumption
    specialize pt_IH ((v (Classical.choice $ SN_inv_appx$ .intro SN_n)).length, num_succ n)
    apply @pt_IH ?_ n (Classical.choice $ SN_inv_appx $ .intro SN_n) rfl Red_z Red_f
    apply Prod.Lex.right'
    refine Nat.le_of_eq ?_ ; apply succ_len_v
    simp [num_succ]

theorem all_Red (e : Exp α) : Red e :=
  by
  induction e ; all_goals clear α

  case var => apply Red_var

  case K α β =>
    unfold Red ; intro x Red_x
    unfold Red ; intro y Red_y
    exact Red_K Red_x Red_y

  case S α β γ =>
    unfold Red ; intro x Red_x
    unfold Red ; intro y Red_y
    unfold Red ; intro z Red_z
    exact Red_S Red_x Red_y Red_z

  case app α β f x f_IH x_IH => apply f_IH ; assumption

  case zero => apply Red_zero

  case succ => unfold Red ; apply Red_succ

  case recN α =>
    unfold Red ; intro z Red_z
    unfold Red ; intro f Red_f
    unfold Red ; intro n Red_n
    exact
      Red_recN (Classical.choice (Red_SN z Red_z)) (Classical.choice (Red_SN f Red_f))
        (Classical.choice (Red_SN n Red_n)) lex_wellfounded Red_z Red_f

theorem all_SN (e : Exp α) : Nonempty (SN e) := Red_SN e (all_Red e)
