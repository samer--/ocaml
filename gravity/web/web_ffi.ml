(* Minimal DOM, Canvas 2D, and browser API bindings for Melange. *)

type document
type window
type location
type canvas
type ctx
type canvas_rect
type text_metrics
type element
type blob
type key_event
type mouse_event
type wheel_event
type resize_event
type response

external document : document = "document"
external window : window = "window"

external get_element_by_id : document -> string -> canvas = "getElementById" [@@mel.send]
external create_element : document -> string -> element = "createElement" [@@mel.send]
external body : document -> element = "body" [@@mel.get]
external append_child : element -> element -> unit = "appendChild" [@@mel.send]
external remove_child : element -> element -> unit = "removeChild" [@@mel.send]

external inner_width : window -> float = "innerWidth" [@@mel.get]
external inner_height : window -> float = "innerHeight" [@@mel.get]
external device_pixel_ratio : window -> float = "devicePixelRatio" [@@mel.get]
external location : window -> location = "location" [@@mel.get]
external search : location -> string = "search" [@@mel.get]
external focus : canvas -> unit = "focus" [@@mel.send]
external alert : window -> string -> unit = "alert" [@@mel.send]

external get_context : canvas -> string -> ctx = "getContext" [@@mel.send]
external set_canvas_width : canvas -> int -> unit = "width" [@@mel.set]
external set_canvas_height : canvas -> int -> unit = "height" [@@mel.set]

external set_fill_style : ctx -> string -> unit = "fillStyle" [@@mel.set]
external set_stroke_style : ctx -> string -> unit = "strokeStyle" [@@mel.set]
external set_line_width : ctx -> float -> unit = "lineWidth" [@@mel.set]
external set_font : ctx -> string -> unit = "font" [@@mel.set]
external set_transform :
  ctx -> float -> float -> float -> float -> float -> float -> unit
  = "setTransform" [@@mel.send]
external begin_path : ctx -> unit = "beginPath" [@@mel.send]
external close_path : ctx -> unit = "closePath" [@@mel.send]
external move_to : ctx -> float -> float -> unit = "moveTo" [@@mel.send]
external line_to : ctx -> float -> float -> unit = "lineTo" [@@mel.send]
external arc : ctx -> float -> float -> float -> float -> float -> unit
  = "arc" [@@mel.send]
external rect : ctx -> float -> float -> float -> float -> unit = "rect" [@@mel.send]
external fill : ctx -> unit = "fill" [@@mel.send]
external stroke : ctx -> unit = "stroke" [@@mel.send]
external fill_rect : ctx -> float -> float -> float -> float -> unit = "fillRect" [@@mel.send]
external save : ctx -> unit = "save" [@@mel.send]
external restore : ctx -> unit = "restore" [@@mel.send]
external translate : ctx -> float -> float -> unit = "translate" [@@mel.send]
external scale : ctx -> float -> float -> unit = "scale" [@@mel.send]
external rotate : ctx -> float -> unit = "rotate" [@@mel.send]
external fill_text : ctx -> string -> float -> float -> unit = "fillText" [@@mel.send]
external measure_text : ctx -> string -> text_metrics = "measureText" [@@mel.send]
external text_metrics_width : text_metrics -> float = "width" [@@mel.get]

external get_bounding_client_rect : canvas -> canvas_rect = "getBoundingClientRect" [@@mel.send]
external rect_left : canvas_rect -> float = "left" [@@mel.get]
external rect_top : canvas_rect -> float = "top" [@@mel.get]

external key : key_event -> string = "key" [@@mel.get]
external key_shift : key_event -> bool = "shiftKey" [@@mel.get]
external key_ctrl : key_event -> bool = "ctrlKey" [@@mel.get]
external key_meta : key_event -> bool = "metaKey" [@@mel.get]
external key_alt : key_event -> bool = "altKey" [@@mel.get]
external key_prevent_default : key_event -> unit = "preventDefault" [@@mel.send]

external mouse_client_x : mouse_event -> float = "clientX" [@@mel.get]
external mouse_client_y : mouse_event -> float = "clientY" [@@mel.get]
external mouse_button : mouse_event -> int = "button" [@@mel.get]
external mouse_shift : mouse_event -> bool = "shiftKey" [@@mel.get]
external mouse_prevent_default : mouse_event -> unit = "preventDefault" [@@mel.send]

external wheel_delta_y : wheel_event -> float = "deltaY" [@@mel.get]
external wheel_delta_mode : wheel_event -> int = "deltaMode" [@@mel.get]
external wheel_prevent_default : wheel_event -> unit = "preventDefault" [@@mel.send]
external resize_prevent_default : resize_event -> unit = "preventDefault" [@@mel.send]

external add_key_listener : window -> string -> (key_event -> unit) -> unit
  = "addEventListener" [@@mel.send]
external add_resize_listener : window -> string -> (resize_event -> unit) -> unit
  = "addEventListener" [@@mel.send]
external add_mouse_listener : canvas -> string -> (mouse_event -> unit) -> unit
  = "addEventListener" [@@mel.send]
external add_wheel_listener : canvas -> string -> (wheel_event -> unit) -> unit
  = "addEventListener" [@@mel.send]

external request_animation_frame : window -> (float -> unit) -> int
  = "requestAnimationFrame" [@@mel.send]
external cancel_animation_frame : window -> int -> unit
  = "cancelAnimationFrame" [@@mel.send]

external make_blob : string array -> blob = "Blob" [@@mel.new]
external create_object_url : blob -> string = "createObjectURL" [@@mel.scope "URL"]
external revoke_object_url : string -> unit = "revokeObjectURL" [@@mel.scope "URL"]
external set_href : element -> string -> unit = "href" [@@mel.set]
external set_download : element -> string -> unit = "download" [@@mel.set]
external click : element -> unit = "click" [@@mel.send]

external decode_uri_component : string -> string = "decodeURIComponent"

external fetch : string -> response Js.Promise.t = "fetch"
external response_ok : response -> bool = "ok" [@@mel.get]
external response_status : response -> int = "status" [@@mel.get]
external response_text : response -> string Js.Promise.t = "text" [@@mel.send]
