# SPDX-FileCopyrightText: Copyright (c) 2026 Objectionary.com
# SPDX-License-Identifier: MIT

import pytest
from hamcrest import assert_that, equal_to, is_not
from phi_compare import canonical


@pytest.mark.parametrize(
    ("left", "right"),
    [
        ("Φ ↦ ⟦y ↦ Φ, x ↦ Φ⟧", "⟦x↦Φ,y↦Φ⟧"),
        ("⟦ρ↦⟦y↦∅,x↦ξ⟧,λ⤍Fn⟧", "⟦λ⤍Fn,ρ↦⟦x↦ξ,y↦∅⟧⟧"),
        ("⟦a↦⟦x↦∅,y↦∅⟧(x↦⟦s↦Φ,t↦⊥⟧),b↦Φ⟧", "⟦b↦Φ,a↦⟦y↦∅,x↦∅⟧(x↦⟦t↦⊥,s↦Φ⟧)⟧"),
        ("⟦⟧", " ⟦ ⟧ "),
    ],
)
def test_ignores_only_binding_order_and_unquoted_whitespace(left, right):
    assert_that(canonical(left), equal_to(canonical(right)))


@pytest.mark.parametrize(
    ("left", "right"),
    [
        ("⟦a↦⊥⟧", "⊥"),
        ("⟦a↦Φ,b↦⊥⟧", "⟦a↦⊥,b↦Φ⟧"),
        ("⟦a↦∅⟧", "⟦a↦⊥⟧"),
        ("⟦a↦Φ,a↦Φ⟧", "⟦a↦Φ⟧"),
        ("⟦λ⤍Fn,Δ⤍01-⟧", "⟦λ⤍Other,Δ⤍01-⟧"),
        ("Φ.x.y", "Φ.y.x"),
        ("Φ(x↦ξ)(y↦⊥)", "Φ(y↦⊥)(x↦ξ)"),
        ('⟦"ρ"↦Φ⟧', "⟦ρ↦Φ⟧"),
        ('⟦"a b"↦Φ⟧', '⟦"ab"↦Φ⟧'),
        ('⟦"a,b"↦Φ⟧', '⟦"b,a"↦Φ⟧'),
    ],
)
def test_rejects_different_terms(left, right):
    assert_that(canonical(left), is_not(equal_to(canonical(right))))


@pytest.mark.parametrize("term", ["", "Φ ↦ ", "⟦x↦Φ", "⟦x↦Φ)", "⟦x↦Φ,⟧", '⟦"x↦Φ⟧'])
def test_rejects_empty_or_unbalanced_output(term):
    with pytest.raises(ValueError):
        canonical(term)
