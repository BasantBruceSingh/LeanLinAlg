import Mathlib.Basic.Complex.Basic

open Complex

inductive ScalarField where
  | real
  | complex

abbrev ScalarField.scalar : ScalarField → Type
  | .real => ℝ
  | .complex => ℂ

abbrev Cn (field : ScalarField) := List field.scalar

noncomputable instance (field : ScalarField) : Add field.scalar := by
  cases field <;> infer_instance

instance (field : ScalarField) : Zero field.scalar := by
  cases field <;> infer_instance

noncomputable def add {field : ScalarField} (l1 l2 : Cn field) : Cn field :=
  match l1, l2 with
  | _, [] => []
  | [], _ => []
  | hd1 :: tl1, hd2 :: tl2 => (hd1 + hd2) :: add tl1 tl2

noncomputable def isZero (n : ℂ) : Bool := by
  classical
  exact if n = 0 then true else false

def zero_n {field : ScalarField} (n : Nat) : Cn field :=
  List.replicate n 0
