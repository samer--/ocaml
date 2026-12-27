.PHONY: run broadway web web-serve

run:
	dune build
	sleep 1 && ./gravity 

broadway:
	scripts/broadway.sh $(ARGS)

web:
	dune build @web

web-serve: web
	python3 -m http.server --bind 127.0.0.1 --directory _build/default/web/dist 8000
