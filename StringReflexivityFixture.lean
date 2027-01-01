-- Exact literal String equalities exercised by rawStrings, simprocString, and
-- string_neq_kernel_cost. Every result is a source-level reflexivity proof.
theorem raw_empty : r"" = "" := rfl
theorem raw_empty_hash : r#""# = "" := rfl
theorem raw_hi : r"hi" = "hi" := rfl
theorem raw_hi_hash : r#"hi"# = "hi" := rfl
theorem raw_quotes : r#""hello""# = "\"hello\"" := rfl
theorem raw_quotes_sentence : r#""hello" said the world"# = "\"hello\" said the world" := rfl
theorem raw_quote : r#"""# = "\"" := rfl
theorem raw_backslash_n : r"\n" = "\\n" := rfl
theorem raw_backslash : r"\" = "\\" := rfl
theorem raw_hash : r#"#"# = "#" := rfl
theorem raw_hash_close : r##"need two #'s in "# to close"## = "need two #'s in \"# to close" := rfl
theorem raw_rust_reference : r##"foo #"# bar"## = "foo #\"# bar" := rfl
theorem simproc_string_equal : "hello" = "hello" := rfl
theorem kernel_cost_string_equal : "hello" = "hello" := by simp
theorem raw_unicode_two_byte : "é" = "é" := rfl
theorem raw_unicode_four_byte : "𝄞" = "𝄞" := rfl
